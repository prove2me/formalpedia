-- Prove2me | solution 1 for PositivityTheory.ThK.SplitLoc.Unr.isOpen_dShell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T13:03:50.083435+00:00
-- url     : https://prove2.me/submissions/25200116-e87d-4b95-ae19-04743df2bc1f

import Definitions.hex_ac.hex_1c.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitLoc
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_9e.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PowDvdOfHermMatEq
import Definitions.hex_22.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyDeepSubset
import Definitions.hex_d7.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormLeOfCompleteHomogeneousLe
import Definitions.hex_22.hex_0b.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_UpperProjectionInverseTransposeRightInverse
import Theorems.hex_55.hex_25.Thm_PositivityTheory_ThK_SplitLoc_Unr_dShell_eq_iUnion
import Theorems.hex_77.hex_27.Thm_PositivityTheory_ThK_SplitLoc_Unr_isOpen_shellSet
import Theorems.hex_ec.hex_49.Thm_GlobalTheory_SplitFlip_exists_isUnif


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix
open scoped NNReal ENNReal Pointwise
noncomputable section
open PositivityTheory PositivityTheory.ThK PositivityTheory.ThK.SplitLoc PositivityTheory.ThK.SplitLoc.Unr
open GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.SmGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.ThK.SplitLoc.Unr
theorem _root_.solution (n : ℕ) (m : ℤ) : IsOpen (dShell (k := k) n m) := by
  obtain ⟨ϖ, hϖ⟩ := exists_isUnif (k := k)
  rw [dShell_eq_iUnion hϖ]
  exact isOpen_iUnion fun e => isOpen_shellSet ϖ e.1
end PositivityTheory.ThK.SplitLoc.Unr
