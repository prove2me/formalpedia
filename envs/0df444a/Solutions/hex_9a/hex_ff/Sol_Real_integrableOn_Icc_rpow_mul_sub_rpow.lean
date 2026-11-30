-- Prove2me | solution 1 for Real.integrableOn_Icc_rpow_mul_sub_rpow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:02:25.489046+00:00
-- url     : https://prove2.me/submissions/dd0abf90-99d9-463e-9421-12ca09f30067

module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Probability.Distributions.Beta
public import Definitions.hex_1c.hex_db.Def_Pochhammer_BetaIntegral
public import Theorems.hex_ba.hex_22.Thm_Complex_intervalIntegrable_betaKernel_scaled

set_option autoImplicit true
@[expose] public section
open MeasureTheory
public section
noncomputable section
open Real
namespace Real
theorem _root_.solution
    {a c s : ℝ} (ha : 0 < a) (hc : 0 < c) (hs : 0 ≤ s) :
    IntegrableOn (fun t : ℝ => t ^ (a - 1) * (s - t) ^ (c - 1)) (Set.Icc 0 s) := by
  have h := (intervalIntegrable_iff_integrableOn_Icc_of_le hs).mp
    (Complex.intervalIntegrable_betaKernel_scaled
      (u := (a : ℂ)) (v := (c : ℂ)) (by simpa) (by simpa) hs)
  refine IntegrableOn.congr_fun h.norm (fun t ht => ?_) measurableSet_Icc
  have hcast : (t : ℂ) ^ ((a : ℂ) - 1) * ((s : ℂ) - t) ^ ((c : ℂ) - 1) =
      ((t ^ (a - 1) * (s - t) ^ (c - 1) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_cpow ht.1,
      Complex.ofReal_cpow (sub_nonneg.mpr ht.2), Complex.ofReal_sub, Complex.ofReal_one]
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  exact mul_nonneg (Real.rpow_nonneg ht.1 _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _)
end Real
