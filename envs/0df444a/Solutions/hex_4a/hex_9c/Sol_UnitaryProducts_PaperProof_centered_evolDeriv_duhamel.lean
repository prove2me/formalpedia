-- Prove2me | solution 1 for UnitaryProducts.PaperProof.centered_evolDeriv_duhamel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:22:51.070478+00:00
-- url     : https://prove2.me/submissions/961a5823-7005-4206-809f-1a63653ad7f4

module
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Definitions.hex_83.hex_25.Def_UnitaryProducts_PaperProof_CenteredDuhamel
public import Theorems.hex_8b.hex_5e.Thm_UnitaryProducts_evolDeriv_apply
public import Theorems.hex_15.hex_7a.Thm_UnitaryProducts_evol_mul_phiSeries_eq


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Real Set Filter MeasureTheory Matrix
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution [NeZero d] (Θ Ωd : 𝕄) :
    evolDeriv Θ Ωd = -I • ∫ σ in (0 : ℝ)..1,
      evol Θ σ * Ωd * evol Θ (1 - σ) := by
  rw [evolDeriv_apply, evol_mul_phiSeries_eq]
  congr 1
  have h := intervalIntegral.integral_comp_sub_left
    (fun σ : ℝ ↦ evol Θ σ * Ωd * evol Θ (1 - σ)) 1
    (a := 0) (b := 1)
  simpa only [sub_self, sub_zero, sub_sub_cancel] using h
end UnitaryProducts.PaperProof
