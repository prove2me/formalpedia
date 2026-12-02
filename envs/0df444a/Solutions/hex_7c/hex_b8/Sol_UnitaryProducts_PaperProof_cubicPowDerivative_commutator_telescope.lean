-- Prove2me | solution 1 for UnitaryProducts.PaperProof.cubicPowDerivative_commutator_telescope
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:56:59.214644+00:00
-- url     : https://prove2.me/submissions/f2110c09-f124-4f4a-872e-aac50ab59719

module
public import Definitions.hex_2b.hex_0d.Def_UnitaryProducts_PaperProof_UnifiedDerivative
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Theorems.hex_2d.hex_74.Thm_UnitaryProducts_PaperProof_cubicPowDerivative_inner
public import Theorems.hex_5a.hex_53.Thm_UnitaryProducts_PaperProof_adL_commutator

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Real Set Filter
open scoped Topology BigOperators Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution (Ω B D : 𝕄) (n : ℕ) :
    cubicPowDerivative (adL Ω) (adL (adL Ω B)) n D =
      (adL Ω ^ n) (adL B D) - adL B ((adL Ω ^ n) D) := by
  rw [adL_commutator, cubicPowDerivative_inner]
  rfl
end UnitaryProducts.PaperProof
