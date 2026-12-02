-- Prove2me | solution 1 for UnitaryProducts.PaperProof.continuous_centeredConjugation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:20:31.887149+00:00
-- url     : https://prove2.me/submissions/3ed65f8d-3ea2-4033-81c7-8a51fb27593f

module
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Definitions.hex_83.hex_25.Def_UnitaryProducts_PaperProof_CenteredDuhamel
public import Theorems.hex_c2.hex_5b.Thm_UnitaryProducts_continuous_evol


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
    Continuous (fun τ : ℝ ↦ evol Ω (-τ) * D * evol Ω τ) :=
  (((continuous_evol Ω).comp continuous_neg).mul continuous_const).mul (continuous_evol Ω)
end UnitaryProducts.PaperProof
