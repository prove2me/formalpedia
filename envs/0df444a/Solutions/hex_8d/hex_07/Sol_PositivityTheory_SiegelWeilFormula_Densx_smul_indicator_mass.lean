-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Densx.smul_indicator_mass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:47:55.996158+00:00
-- url     : https://prove2.me/submissions/bd997d2b-694c-4ded-b741-e31d7010ec08

import Definitions.hex_1c.hex_01.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelDensities_Pieces
import Definitions.hex_0b.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockOneStepConst
import Definitions.hex_3f.hex_1e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelDensities_SmulIndicatorMass
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Densx
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory Topology Filter GlobalTheory.CompanionTheory.SW
open scoped TensorProduct ENNReal NNReal
namespace PositivityTheory.SiegelWeilFormula.Densx
theorem _root_.solution {α : Type} [MeasurableSpace α] {β : Type} (k : ℝ≥0) (μ : Measure α) (A B : Set α)
    (L : Set β) (y : β) (h : μ A = L.indicator (fun _ => μ B) y) :
    (k • μ) A = L.indicator (fun _ => (k • μ) B) y := by
  by_cases hy : y ∈ L
  · rw [Set.indicator_of_mem hy] at h ⊢
    rw [Measure.smul_apply, Measure.smul_apply, h]
  · rw [Set.indicator_of_notMem hy] at h ⊢
    rw [Measure.smul_apply, h, smul_zero]
end PositivityTheory.SiegelWeilFormula.Densx
