-- Prove2me | solution 1 for PositivityTheory.KB.JoinReconstruction.mn_contOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:21:25.087994+00:00
-- url     : https://prove2.me/submissions/df458863-5ecb-4e57-a7e0-e50b992ce5dc

import Definitions.hex_09.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBridgeAlt
import Definitions.hex_ca.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_NormSqLeSum
import Definitions.hex_ba.hex_0c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_HkIterContOn
import Theorems.hex_22.hex_cf.Thm_PositivityTheory_KB_JoinReconstruction_fin_of_ne
import Theorems.hex_93.hex_de.Thm_PositivityTheory_KB_JoinReconstruction_mn_zero
import Theorems.hex_fc.hex_b1.Thm_PositivityTheory_KB_JoinReconstruction_mn_fin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.JoinReconstruction
open PositivityTheory.KB
variable {G : Type} [Group G]
namespace PositivityTheory.KB.JoinReconstruction
theorem _root_.solution (S : Subgroup G) {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : Quotient (QuotientGroup.rightRel S) → X → E) {s : Set X} (he : ∀ c, ContinuousOn (e c) s) :
    ContinuousOn (fun x => mn S fun c => e c x) s := by
  by_cases h : S.index = 0
  · simp only [mn_zero h]
    exact continuousOn_const
  · haveI := fin_of_ne h
    letI := Fintype.ofFinite (Quotient (QuotientGroup.rightRel S))
    simp only [mn_fin]
    exact (continuousOn_finset_sum _ fun c _ => he c).const_smul _
end PositivityTheory.KB.JoinReconstruction
