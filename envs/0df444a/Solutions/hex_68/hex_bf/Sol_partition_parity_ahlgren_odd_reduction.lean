-- Prove2me | solution 1 for partition_parity_ahlgren_odd_reduction
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-19T04:33:58.874946+00:00
-- url     : https://prove2.me/submissions/fbf2b33b-f602-4051-a538-78d98b59b3e1

import Mathlib

open Real Filter Asymptotics

theorem solution
    (h1 : ∃ b : ℕ → ℤ,
      PowerSeries.mk b * (PowerSeries.expand 3 (by decide)
        (PowerSeries.pentagonalSeries ℤ)) ^ 8 = 1 ∧
      ∀ m : ℕ, Odd (b m) ↔ 24 ∣ m ∧ Odd (Fintype.card (Nat.Partition (m / 24))))
    (seed : ∀ s u : ℕ, 0 < s → s < u → ∃ n : ℕ, n ≡ s [MOD u] ∧ Odd (Fintype.card (Nat.Partition n)))
    (modular : ∀ b : ℕ → ℤ,
      PowerSeries.mk b * (PowerSeries.expand 3 (by decide)
        (PowerSeries.pentagonalSeries ℤ)) ^ 8 = 1 →
      ∀ s u : ℕ, 0 < s → s < u →
      ∃ (L k : ℕ) (F : ModularForm
          (↑(CongruenceSubgroup.Gamma1 L) : Subgroup (GL (Fin 2) ℝ)) (12 * (k : ℤ) - 4)),
        0 < L ∧ UpperHalfPlane.qExpansion 1 F =
          UpperHalfPlane.qExpansion 1 ModularForm.discriminant ^ k *
            PowerSeries.mk (fun j : ℕ =>
              if j + 1 ≡ 24 * s [MOD 24 * u] then (b (j + 1) : ℂ) else 0))
    (count : ∀ (L k : ℕ) (F : ModularForm
        (↑(CongruenceSubgroup.Gamma1 L) : Subgroup (GL (Fin 2) ℝ)) (12 * (k : ℤ) - 4))
        (a : ℕ → ℤ), 0 < L →
      UpperHalfPlane.qExpansion 1 F =
        UpperHalfPlane.qExpansion 1 ModularForm.discriminant ^ k *
          PowerSeries.mk (fun j => (a j : ℂ)) →
      (∃ j : ℕ, 0 < j ∧ Odd (a j)) →
      (fun X : ℝ ↦ √X / X.log.log) =O[atTop]
        fun X : ℝ ↦ ({j : ℕ | (j : ℝ) ≤ X ∧ Odd (a j)}.ncard : ℝ)) :
    ∀ r t, 0 < t →
      (fun X : ℝ ↦ √X / X.log) =O[atTop]
        fun X : ℝ ↦ ({n : ℕ | n ≤ X ∧ n ≡ r [MOD t] ∧ Odd (Fintype.card (Nat.Partition n))}.ncard : ℝ) := by
  have compare_logs :
      (fun X : ℝ ↦ √X / X.log) =O[atTop] (fun X : ℝ ↦ √X / X.log.log) := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [eventually_gt_atTop (Real.exp 1)] with X hx
    have hl := Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos 1) hx) |>.mpr hx
    have hp := Real.log_pos hl
    have hpos : 0 < X.log := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
      abs_of_nonneg (div_nonneg (sqrt_nonneg X) hpos.le),
      abs_of_nonneg (div_nonneg (sqrt_nonneg X) hp.le)]
    exact div_le_div_of_nonneg_left (sqrt_nonneg X) hp (Real.log_le_self hpos.le)
  obtain ⟨b, hb, hpar⟩ := h1
  intro r t ht
  let s := r % t + t
  let u := t + t
  have hs : 0 < s := by unfold s; omega
  have hsu : s < u := by
    have := Nat.mod_lt r ht
    unfold s u
    omega
  have hsr : s ≡ r [MOD t] := by simp [Nat.ModEq, s]
  let a : ℕ → ℤ := fun j =>
    if j + 1 ≡ 24 * s [MOD 24 * u] then b (j + 1) else 0
  have support (j : ℕ) : Odd (a j) ↔
      j + 1 ≡ 24 * s [MOD 24 * u] ∧ 24 ∣ j + 1 ∧
      Odd (Fintype.card (Nat.Partition ((j + 1) / 24))) := by
    simp only [a]
    split_ifs with h
    · simp [h, hpar]
    · simp [h]
  obtain ⟨n, hn, hodd⟩ := seed s u hs hsu
  have hnpos : 0 < n := by
    change n % u = s % u at hn
    rw [Nat.mod_eq_of_lt hsu] at hn
    exact (show 0 < n % u by rw [hn]; exact hs).trans_le (Nat.mod_le n u)
  have nonconstant : ∃ j : ℕ, 0 < j ∧ Odd (a j) := by
    refine ⟨24 * n - 1, by omega, (support _).mpr ?_⟩
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 24 * n), Nat.mul_div_cancel_left _ (by decide : 0 < 24)]
    exact ⟨hn.mul_left' 24, dvd_mul_right _ _, hodd⟩
  obtain ⟨L, k, F, hL, hF⟩ := modular b hb s u hs hsu
  have hcount := count L k F a hL (by simpa [a, apply_ite] using hF) nonconstant
  refine compare_logs.trans (hcount.trans (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩))
  filter_upwards with X
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (Nat.cast_nonneg _)]
  apply Nat.cast_le.mpr
  refine Set.ncard_le_ncard_of_injOn (fun j : ℕ => (j + 1) / 24) ?_ ?_ ?_
  · rintro j ⟨hj, ha⟩
    obtain ⟨hc, hd, hp⟩ := (support j).mp ha
    have he := Nat.mul_div_cancel' hd
    have hm : (j + 1) / 24 ≡ s [MOD u] := by
      apply Nat.ModEq.mul_left_cancel' (by decide : 24 ≠ 0)
      rwa [he]
    have hle : (j + 1) / 24 ≤ j := by omega
    exact ⟨(Nat.cast_le.mpr hle).trans hj, (hm.of_dvd (dvd_add (dvd_refl t) (dvd_refl t))).trans hsr, hp⟩
  · intro i hi j hj he
    have hi' := ((support i).mp hi.2).2.1
    have hj' := ((support j).mp hj.2).2.1
    change (i + 1) / 24 = (j + 1) / 24 at he
    omega
  · exact (Set.finite_Iic ⌊X⌋₊).subset fun n hn => Nat.le_floor hn.1
