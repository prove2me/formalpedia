-- Prove2me | solution 1 for PositivityTheory.KB.LocalOverlapAverage.SimpM.ae_mem_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:32:50.5796+00:00
-- url     : https://prove2.me/submissions/edaf16b3-c96d-4454-99eb-0230648a3d43

import Mathlib
import Definitions.hex_70.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CompactLocalSets_SimpBdM
import Theorems.hex_93.hex_8b.Thm_PositivityTheory_KB_LocalOverlapAverage_SimpM_nm_fin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.LocalOverlapAverage PositivityTheory.KB.LocalOverlapAverage.SimpM
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
namespace PositivityTheory.KB.LocalOverlapAverage.SimpM
theorem _root_.solution (μ : Measure V) {B : Set V} (hB : MeasurableSet B) (hBt : μ B ≠ ⊤) (q : ℕ) :
    ∀ᵐ y ∂(Measure.pi fun _ : Fin (q + 1) => nm μ B), y ∈ Set.univ.pi fun _ => B := by
  haveI := nm_fin μ B hBt
  have h : ∀ᵐ x ∂(nm μ B), x ∈ B := Measure.ae_smul_measure (ae_restrict_mem hB) _
  simp only [Set.mem_univ_pi]
  exact ae_all_iff.2 fun i => Measure.tendsto_eval_ae_ae.eventually h
end PositivityTheory.KB.LocalOverlapAverage.SimpM
