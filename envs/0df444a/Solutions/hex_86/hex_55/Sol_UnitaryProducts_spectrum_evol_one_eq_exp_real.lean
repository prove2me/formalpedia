-- Prove2me | solution 1 for UnitaryProducts.spectrum_evol_one_eq_exp_real
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:23:39.896964+00:00
-- url     : https://prove2.me/submissions/6eb043ed-98d9-4c8f-8b4a-781ad336a64b

module
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Theorems.hex_6c.hex_63.Thm_UnitaryProducts_evol_one_eq_cfc_exp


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
theorem _root_.solution {H : 𝕄} (hH : H.IsHermitian)
    {z : ℂ} (hz : z ∈ spectrum ℂ (evol H 1)) :
    ∃ u : ℝ, |u| ≤ ‖H‖ ∧ z = Complex.exp (-I * (u : ℂ)) := by
  have hsa := Matrix.isHermitian_iff_isSelfAdjoint.mp hH
  rw [evol_one_eq_cfc_exp H hH,
    cfc_map_spectrum (fun z : ℂ ↦ Complex.exp (-I * z)) H hsa.isStarNormal
      (by fun_prop)] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  have he : x = (x.re : ℂ) := IsSelfAdjoint.mem_spectrum_eq_re hsa hx
  refine ⟨x.re, ?_, congrArg (fun y : ℂ ↦ Complex.exp (-I * y)) he⟩
  have hb := spectrum.norm_le_norm_of_mem hx
  rwa [he, Complex.norm_real, Real.norm_eq_abs] at hb
end UnitaryProducts
