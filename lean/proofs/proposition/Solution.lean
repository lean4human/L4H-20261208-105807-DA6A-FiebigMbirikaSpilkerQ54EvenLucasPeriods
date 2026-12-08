-- trureturing-ref: 319003fd4fb142c40fd66dcc33ac1295944461b1
import Target
import D5.S1.Recurrence.LucasEvenPeriods

open D5.S1.Recurrence.LucasEvenDescent
open D5.S1.Recurrence.LucasCompanion

private theorem leastNat_eq_sInf {s : Set ℕ} {n : ℕ} (hn : IsLeast s n) : sInf s = n :=
  le_antisymm (Nat.sInf_le hn.1) (hn.2 (Nat.sInf_mem ⟨n, hn.1⟩))

private theorem recurrence_pair {m : ℕ} (p : ZMod m) (f : ℤ → ZMod m)
    (hf : ∀ n : ℤ, f (n + 2) = p * f (n + 1) - f n) (r : ℕ) :
    lucasPair p (f 0) (f 1) r = (f r, f ((r : ℤ) + 1)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp [lucasPair, ih, Nat.cast_succ, add_assoc, ← hf]

private theorem u_pair {m : ℕ} (p : ZMod m) (r : ℕ) :
    lucasPair p 0 1 r = (lucasU p 1 r, lucasU p 1 ((r : ℤ) + 1)) := by
  have h := lucas_recurrence p (1 : (ZMod m)ˣ)
  simpa only [h.1, h.2.1] using
    recurrence_pair p (lucasU p 1) (by simpa using h.2.2) r

private theorem v_pair {m : ℕ} (p : ZMod m) (r : ℕ) :
    lucasPair p 2 p r = (lucasV p 1 r, lucasV p 1 ((r : ℤ) + 1)) := by
  have h := lucasV_recurrence p (1 : (ZMod m)ˣ)
  simpa only [h.1, h.2.1] using
    recurrence_pair p (lucasV p 1) (by simpa using h.2.2) r

private theorem u_return_iff {m : ℕ} (p : ZMod m) (r : ℕ) :
    lucasPair p 0 1 r = (0, 1) ↔ companion p 1 ^ r = 1 := by
  have shape : (↑(companion p 1 ^ (r : ℤ)) : Matrix (Fin 2) (Fin 2) (ZMod m)) =
      !![lucasU p 1 ((r : ℤ) + 1), -(1 : ZMod m) * lucasU p 1 r;
         lucasU p 1 r, lucasU p 1 ((r : ℤ) + 1) - p * lucasU p 1 r] :=
    companion_power_shape p 1 r
  rw [u_pair, Prod.mk.injEq, ← Units.val_inj, ← zpow_natCast (companion p 1),
    shape, Units.val_one]
  constructor
  · rintro ⟨hu, hu'⟩
    rw [hu, hu']
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · intro h
    exact ⟨by simpa using congrArg (fun A : Matrix (Fin 2) (Fin 2) (ZMod m) => A 1 0) h,
      by simpa using congrArg (fun A : Matrix (Fin 2) (Fin 2) (ZMod m) => A 0 0) h⟩

private theorem v_return_iff {m : ℕ} (p : ZMod m) (r : ℕ) :
    lucasPair p 2 p r = (2, p) ↔ Function.Periodic (lucasV p 1) (r : ℤ) := by
  rw [v_pair, Prod.mk.injEq]
  have h := lucasV_recurrence p (1 : (ZMod m)ˣ)
  constructor
  · rintro ⟨h0, h1⟩ n
    let f := lucasV p 1
    change f (n + r) = f n
    have hRec (i : ℤ) : f (i + 2) = p * f (i + 1) - f i := by
      simpa [f] using h.2.2 i
    suffices ∀ i : ℤ, f (i + r) = f i ∧ f (i + 1 + r) = f (i + 1) from (this n).1
    intro i
    induction i using Int.induction_on with
    | zero =>
      exact ⟨by simpa [f, h.1] using h0, by simpa [f, add_comm, h.2.1] using h1⟩
    | succ i ih =>
      refine ⟨ih.2, ?_⟩
      rw [show (i : ℤ) + 1 + 1 + r = (i : ℤ) + r + 2 by omega,
        show (i : ℤ) + 1 + 1 = (i : ℤ) + 2 by omega, hRec, hRec,
        show (i : ℤ) + r + 1 = (i : ℤ) + 1 + r by omega, ih.1, ih.2]
    | pred i ih =>
      refine ⟨?_, by simpa only [sub_add_cancel] using ih.1⟩
      have hl := hRec (-(i : ℤ) - 1 + r)
      have hr := hRec (-(i : ℤ) - 1)
      rw [show -(i : ℤ) - 1 + r + 2 = -(i : ℤ) + 1 + r by omega,
        show -(i : ℤ) - 1 + r + 1 = -(i : ℤ) + r by omega, ih.1, ih.2] at hl
      rw [show -(i : ℤ) - 1 + 2 = -(i : ℤ) + 1 by omega, sub_add_cancel] at hr
      linear_combination hl - hr
  · intro hp
    exact ⟨by simpa [h.1] using hp 0, by simpa [add_comm, h.2.1] using hp 1⟩

private theorem u_period {m : ℕ} (hm : 0 < m) (p : ZMod m) :
    lucasPeriod p 0 1 = matrixPeriod p 1 := by
  apply leastNat_eq_sInf
  refine ⟨⟨matrixPeriod_zmod_pos m hm p 1, (u_return_iff p _).mpr (pow_orderOf_eq_one _)⟩, ?_⟩
  intro r hr
  exact orderOf_le_of_pow_eq_one hr.1 ((u_return_iff p r).mp hr.2)

private theorem v_period {m : ℕ} [NeZero m] (p : ZMod m) :
    lucasPeriod p 2 p = companionPeriod p 1 := by
  have ⟨hpos, hper, hleast⟩ := companionPeriod_spec p (1 : (ZMod m)ˣ)
  apply leastNat_eq_sInf
  refine ⟨⟨hpos, (v_return_iff p _).mpr hper⟩, ?_⟩
  intro r hr
  exact hleast r hr.1 ((v_return_iff p r).mp hr.2)

private theorem exceptional_values :
    lucasVEntry (0 : ZMod 4) = 1 ∧
      lucasPeriod (0 : ZMod 4) 0 1 = 4 ∧ lucasPeriod (0 : ZMod 4) 2 0 = 2 := by
  refine ⟨leastNat_eq_sInf ⟨by decide, by intro r hr; exact hr.1⟩, ?_, ?_⟩
  · apply leastNat_eq_sInf
    refine ⟨by decide, ?_⟩
    intro r hr
    by_contra! h
    have hrpos := hr.1
    have hreturn := hr.2
    interval_cases r <;> exact (by decide : lucasPair (0 : ZMod 4) 0 1 _ ≠ (0, 1)) hreturn
  · apply leastNat_eq_sInf
    refine ⟨by decide, ?_⟩
    intro r hr
    by_contra! h
    have hrpos := hr.1
    have hreturn := hr.2
    interval_cases r
    exact (by decide : lucasPair (0 : ZMod 4) 2 0 1 ≠ (2, 0)) hreturn

theorem wishpool_solution : wishpool_target_prop := by
  intro p m hp hmEven hm _ _ _
  dsimp only
  let : NeZero m := ⟨by omega⟩
  constructor
  · rintro ⟨r, hrpos, hr⟩
    rw [u_period (by omega : 0 < m), v_period]
    rw [v_pair] at hr
    have hz : ∃ r : ℕ, 0 < r ∧ lucasV (p : ZMod m) 1 r = 0 := ⟨r, hrpos, hr⟩
    have h := D5.S1.Recurrence.LucasEvenPeriods.even_lucas_periods p 1 m hp hmEven hm
      (by simpa only [map_one] using hz)
    simpa only [map_one, true_and, eq_self] using h
  · rintro ⟨rfl, hd⟩
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd p 4).mpr hd]
    exact exceptional_values
