-- Prove2me | solution 1 for ssc_d1_cauchy_integral
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:02.882764+00:00
-- url     : https://prove2.me/submissions/2b8c40c8-15e7-48a6-8f8b-aa2c98ca0c88

import Theorems.hex_43.hex_28.Thm_ssc_d1_grid_derivative
import Theorems.hex_93.hex_18.Thm_ssc_d1_grid_divisibility
import Mathlib.Tactic.FieldSimp


theorem solution (a : ℕ) (b t r : Ssc.D1.Grid a) :
    ∃ d : ℤ, Odd d ∧ ∃ F : Polynomial ℤ,
      Polynomial.C (d:ℚ) * Ssc.D1.shiftedWeight b t r = F.map (Int.castRingHom ℚ) := by
  obtain ⟨d, odd, denominator⟩ := ssc_d1_grid_derivative a b
  obtain ⟨F, numerator⟩ := ssc_d1_grid_divisibility a t r
  have nonzero : Ssc.D1.commonContent a ≠ 0 := by
    unfold Ssc.D1.commonContent
    apply Finset.prod_ne_zero_iff.mpr
    intro q _
    unfold Ssc.D1.dyadicContent
    exact_mod_cast (Nat.gcd_pos_of_pos_right q.val (by positivity : 0 < 2^(a+1))).ne'
  have dnonzero : d ≠ 0 := by obtain ⟨v,hv⟩ := odd; omega
  have scalar : (d:ℚ) * (Ssc.D1.derivativeAt b:ℚ)⁻¹ * (Ssc.D1.commonContent a:ℚ) = 1 := by
    rw [denominator, Int.cast_mul]
    have nd : (d:ℚ) ≠ 0 := by exact_mod_cast dnonzero
    have nc : (Ssc.D1.commonContent a:ℚ) ≠ 0 := by exact_mod_cast nonzero
    field_simp
  refine ⟨d,odd,F,?_⟩
  unfold Ssc.D1.shiftedWeight
  rw [numerator, Polynomial.map_mul, Polynomial.map_C]
  change Polynomial.C (d:ℚ) * (Polynomial.C ((Ssc.D1.derivativeAt b:ℚ)⁻¹) *
    (Polynomial.C (Ssc.D1.commonContent a:ℚ) * F.map (Int.castRingHom ℚ))) = _
  simp only [← mul_assoc, ← Polynomial.C_mul, scalar, Polynomial.C_1, one_mul]
