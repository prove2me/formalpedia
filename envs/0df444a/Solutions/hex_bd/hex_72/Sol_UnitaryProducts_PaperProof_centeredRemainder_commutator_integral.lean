-- Prove2me | solution 1 for UnitaryProducts.PaperProof.centeredRemainder_commutator_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:22:15.539395+00:00
-- url     : https://prove2.me/submissions/0a1a7d47-ff65-408a-b51b-bf83ac39a955

module
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Definitions.hex_83.hex_25.Def_UnitaryProducts_PaperProof_CenteredDuhamel
public import Theorems.hex_87.hex_12.Thm_UnitaryProducts_PaperProof_continuous_centeredConjugation
public import Theorems.hex_53.hex_56.Thm_UnitaryProducts_PaperProof_continuous_centeredPrimitive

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
theorem _root_.solution (Ω D : 𝕄) :
    adL Ω (centeredRemainder Ω D) =
      -I • ∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        ∫ σ in (0 : ℝ)..τ, adL Ω (evol Ω (-σ) * D * evol Ω σ) := by
  rw [centeredRemainder, map_smul,
    ← (adL Ω).intervalIntegral_comp_comm
      ((continuous_centeredPrimitive Ω D).intervalIntegrable _ _)]
  congr 1
  apply intervalIntegral.integral_congr
  intro τ _
  exact ((adL Ω).intervalIntegral_comp_comm
    ((continuous_centeredConjugation Ω D).intervalIntegrable 0 τ)).symm
end UnitaryProducts.PaperProof
