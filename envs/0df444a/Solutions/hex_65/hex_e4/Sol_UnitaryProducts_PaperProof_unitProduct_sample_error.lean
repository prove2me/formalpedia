-- Prove2me | solution 1 for UnitaryProducts.PaperProof.unitProduct_sample_error
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:13:21.362931+00:00
-- url     : https://prove2.me/submissions/29cacc04-3a5b-42b2-b98a-94a7cf9302a5

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
public import Definitions.hex_0d.hex_82.Def_UnitaryProducts_PaperProof_WalkCutFormula
public import Definitions.hex_a6.hex_09.Def_UnitaryProducts_PaperProof_RotatingFrame
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_69.hex_b7.Def_UnitaryProducts_PaperProof_CenteredUnitSteps
public import Theorems.hex_dd.hex_51.Thm_UnitaryProducts_PaperProof_unitProduct_sample_error_chain

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {H A : ℝ → 𝕄} (T : ℕ)
    (hH : IsTimeDepHamiltonian H)
    (hA : IsTimeDepHamiltonian A) :
    ‖(unitProduct A T).1 - (unitProduct H T).1‖ ≤
      ∑ j ∈ Finset.range T, ‖H ((j : ℝ) / T) - A ((j : ℝ) / T)‖ := by
  obtain ⟨hduhamel, hsum⟩ := unitProduct_sample_error_chain T hH hA
  exact hduhamel.trans_eq hsum
end UnitaryProducts.PaperProof
