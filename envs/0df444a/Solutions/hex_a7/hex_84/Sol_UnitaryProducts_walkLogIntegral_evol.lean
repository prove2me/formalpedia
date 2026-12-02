-- Prove2me | solution 1 for UnitaryProducts.walkLogIntegral_evol
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:25:41.644558+00:00
-- url     : https://prove2.me/submissions/1cf79abe-2f57-4feb-9d43-91398dbe888c

module
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Theorems.hex_70.hex_af.Thm_UnitaryProducts_walkLogIntegral_eq_cfc
public import Theorems.hex_c1.hex_05.Thm_UnitaryProducts_spectrum_evol_one_subset_slitPlane
public import Theorems.hex_41.hex_e2.Thm_UnitaryProducts_isStarNormal_evol_one
public import Theorems.hex_6c.hex_63.Thm_UnitaryProducts_evol_one_eq_cfc_exp
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Real Set UnitaryProducts.Corrector Complex
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {H : 𝕄} (hH : H.IsHermitian) (hHn : ‖H‖ < π) :
    walkLogIntegral (evol H 1) = (-I) • H := by
  have hsa := Matrix.isHermitian_iff_isSelfAdjoint.mp hH
  letI : IsStarNormal H := hsa.isStarNormal
  letI := isStarNormal_evol_one hH
  rw [walkLogIntegral_eq_cfc _ (spectrum_evol_one_subset_slitPlane hH hHn),
    evol_one_eq_cfc_exp H hH]
  have hc : ContinuousOn Complex.log
      ((fun z : ℂ ↦ Complex.exp (-I * z)) '' spectrum ℂ H) := by
    apply (show ContinuousOn Complex.log Complex.slitPlane from
      fun z hz ↦ (continuousAt_clog hz).continuousWithinAt).mono
    rw [← cfc_map_spectrum (fun z : ℂ ↦ Complex.exp (-I * z)) H
      hsa.isStarNormal (by fun_prop), ← evol_one_eq_cfc_exp H hH]
    exact spectrum_evol_one_subset_slitPlane hH hHn
  rw [← cfc_comp (R := ℂ) Complex.log (fun z : ℂ ↦ Complex.exp (-I * z)) H
    hsa.isStarNormal hc (by fun_prop)]
  have he : cfc (Complex.log ∘ fun z : ℂ ↦ Complex.exp (-I * z)) H =
      cfc (fun z : ℂ ↦ -I * z) H := by
    refine cfc_congr fun z hz ↦ ?_
    have hzreal : z = (z.re : ℂ) := IsSelfAdjoint.mem_spectrum_eq_re hsa hz
    have hb := (spectrum.norm_le_norm_of_mem hz).trans_lt hHn
    rw [hzreal, Complex.norm_real, Real.norm_eq_abs] at hb
    change Complex.log (Complex.exp (-I * z)) = -I * z
    apply Complex.log_exp
    · rw [hzreal]
      simpa using neg_lt_neg (abs_lt.mp hb).2
    · rw [hzreal]
      have hneg : -z.re < π := by linarith [(abs_lt.mp hb).1]
      simpa using hneg.le
  rw [he, cfc_const_mul_id (-I) H]
end UnitaryProducts
