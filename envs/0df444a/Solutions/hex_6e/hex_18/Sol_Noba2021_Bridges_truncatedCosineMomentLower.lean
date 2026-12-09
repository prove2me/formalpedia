-- Prove2me | solution 1 for Noba2021.Bridges.truncatedCosineMomentLower
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:46:24.524056+00:00
-- url     : https://prove2.me/submissions/fe9505fd-1854-4fb9-a26c-99c0e96a7fb3

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution (x : ℝ) (hx : 1 ≤ |x|) :
    ENNReal.ofReal ((1 - Real.cos (1/2)) / 2 * |x|) ≤
      ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal ((1-Real.cos (t*x))/t^2) ∂volume := by
  let a := |x|
  let C := 1 - Real.cos (1/2)
  have ha : 0 < a := zero_lt_one.trans_le hx
  have hc : 0 ≤ C := sub_nonneg.mpr (Real.cos_le_one _)
  let lo := 1/(2*a)
  let hi := 1/a
  let S := Icc lo hi
  have hlo : 0 < lo := by dsimp [lo]; positivity
  have hhi : hi ≤ 1 := (div_le_iff₀ ha).mpr (by simpa using hx)
  have hs : S ⊆ Ioc (0:ℝ) 1 := fun t ht => ⟨hlo.trans_le ht.1,ht.2.trans hhi⟩
  have hpoint (t : ℝ) (ht : t ∈ S) :
      C * a^2 ≤ (1-Real.cos (t*x))/t^2 := by
    have ht0 : 0 < t := hlo.trans_le ht.1
    have hta : (1/2:ℝ) ≤ t*a := by
      have hh := (div_le_iff₀ (show 0 < 2*a by positivity)).mp ht.1
      linarith
    have hta' : t*a ≤ 1 := (le_div_iff₀ ha).mp ht.2
    have hcos : Real.cos (t*x) ≤ Real.cos (1/2) := by
      rw [← Real.cos_abs, abs_mul, abs_of_nonneg ht0.le]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) (hta'.trans (by linarith [Real.pi_gt_three])) hta
    rw [le_div_iff₀ (sq_pos_of_pos ht0)]
    have hsq : (t*a)^2 ≤ 1 := by nlinarith
    have hM := mul_le_mul_of_nonneg_left hsq hc
    dsimp [C] at hM ⊢
    nlinarith
  calc
    _ = ENNReal.ofReal (C * a^2) * volume S := by
      have hlh : lo ≤ hi := by
        dsimp [lo,hi]
        exact div_le_div_of_nonneg_left zero_le_one ha (by linarith)
      rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp [lo,hi,C,a]
      field_simp [ha.ne'] <;> ring
    _ = ∫⁻ _ in S, ENNReal.ofReal (C * a^2) ∂volume := by
      rw [lintegral_const, Measure.restrict_apply_univ]
    _ ≤ ∫⁻ t in S, ENNReal.ofReal ((1-Real.cos (t*x))/t^2) ∂volume := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact ENNReal.ofReal_le_ofReal (hpoint t ht)
    _ ≤ _ := lintegral_mono' (Measure.restrict_mono hs le_rfl) le_rfl
