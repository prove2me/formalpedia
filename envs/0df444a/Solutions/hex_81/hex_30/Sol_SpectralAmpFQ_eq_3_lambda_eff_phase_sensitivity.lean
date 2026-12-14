-- Prove2me | solution 1 for SpectralAmpFQ.eq_3_lambda_eff_phase_sensitivity
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:34:17.691962+00:00
-- url     : https://prove2.me/submissions/43b4c570-7bc1-410f-9ed3-41d169fc55b3

import Mathlib
import Definitions.hex_78.hex_84.Def_SpectralAmpFQ_Norms

set_option autoImplicit false

open scoped Matrix ComplexOrder
open SpectralAmpFQ

noncomputable section

theorem solution (lam β E₀ : ℝ) (hgap : 0 < E₀ + β)
    (hlt : E₀ + β < lam) :
    HasDerivAt (fun E : ℝ => Real.arccos (2 * (E + β) / lam - 1))
      (-1 / Real.sqrt ((lam - (E₀ + β)) * (E₀ + β))) E₀ ∧
    |deriv (fun E : ℝ => Real.arccos (2 * (E + β) / lam - 1)) E₀|⁻¹ = lamEff lam (E₀ + β) := by
  let g := fun E : ℝ => 2 * (E + β) / lam - 1
  let r := Real.sqrt ((lam - (E₀ + β)) * (E₀ + β))
  have hlam : 0 < lam := hgap.trans hlt
  have hp := mul_pos (sub_pos.mpr hlt) hgap
  have hr : 0 < r := Real.sqrt_pos.2 hp
  have hsquare : 1 - (g E₀) ^ 2 = (2 * r / lam) ^ 2 := by
    unfold g r
    rw [div_pow (2 * Real.sqrt _) lam, mul_pow 2 (Real.sqrt _), Real.sq_sqrt hp.le]
    field_simp
    ring
  have hpos : 0 < 1 - (g E₀) ^ 2 := by rw [hsquare]; positivity
  have hneg : g E₀ ≠ -1 := by
    intro h
    rw [h] at hpos
    norm_num at hpos
  have hone : g E₀ ≠ 1 := by
    intro h
    rw [h] at hpos
    norm_num at hpos
  have hg : HasDerivAt g (2 / lam) E₀ := by
    simpa only [mul_one] using
      ((((hasDerivAt_id' E₀).add_const β).const_mul 2).div_const lam).sub_const 1
  have hd : HasDerivAt (fun E => Real.arccos (g E)) (-1 / r) E₀ := by
    have h := (Real.hasDerivAt_arccos hneg hone).comp E₀ hg
    rw [hsquare, Real.sqrt_sq (by positivity),
      show -(1 / (2 * r / lam)) * (2 / lam) = -1 / r by field_simp] at h
    exact h
  refine ⟨hd, ?_⟩
  change |deriv (fun E => Real.arccos (g E)) E₀|⁻¹ = r
  rw [hd.deriv, neg_div, abs_neg, one_div, abs_inv, inv_inv, abs_of_pos hr]
