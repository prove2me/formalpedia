-- Prove2me | solution 1 for UnitaryProducts.PaperProof.norm_centeredPrimitive_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:21:12.005734+00:00
-- url     : https://prove2.me/submissions/23afb971-33d0-4720-b213-5d3a3f5216d8

module
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Definitions.hex_83.hex_25.Def_UnitaryProducts_PaperProof_CenteredDuhamel
public import Theorems.hex_3f.hex_2a.Thm_UnitaryProducts_evol_mem_unitary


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
theorem _root_.solution {Ω : 𝕄} (hΩ : Ω.IsHermitian) (D : 𝕄) (τ : ℝ) :
    ‖centeredPrimitive Ω D τ‖ ≤ |τ| * ‖D‖ := by
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := τ)
    (f := fun σ : ℝ ↦ evol Ω (-σ) * D * evol Ω σ) (C := ‖D‖) (fun σ _ ↦ by
      rw [CStarRing.norm_mul_mem_unitary _ (evol_mem_unitary hΩ _),
        CStarRing.norm_mem_unitary_mul _ (evol_mem_unitary hΩ _)])
  simpa only [centeredPrimitive, sub_zero, mul_comm] using hb
end UnitaryProducts.PaperProof
