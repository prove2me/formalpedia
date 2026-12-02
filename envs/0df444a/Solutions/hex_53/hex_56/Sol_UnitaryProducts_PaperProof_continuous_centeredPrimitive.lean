-- Prove2me | solution 1 for UnitaryProducts.PaperProof.continuous_centeredPrimitive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:21:17.257385+00:00
-- url     : https://prove2.me/submissions/103f3ddb-8ce8-4f20-ae4d-4a08991bf240

module
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Definitions.hex_83.hex_25.Def_UnitaryProducts_PaperProof_CenteredDuhamel
public import Theorems.hex_87.hex_12.Thm_UnitaryProducts_PaperProof_continuous_centeredConjugation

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
theorem _root_.solution (Ω D : 𝕄) : Continuous (centeredPrimitive Ω D) :=
  intervalIntegral.continuous_primitive
    (fun a b ↦ (continuous_centeredConjugation Ω D).intervalIntegrable a b) 0
end UnitaryProducts.PaperProof
