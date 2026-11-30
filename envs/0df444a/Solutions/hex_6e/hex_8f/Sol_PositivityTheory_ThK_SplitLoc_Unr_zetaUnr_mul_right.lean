-- Prove2me | solution 1 for PositivityTheory.ThK.SplitLoc.Unr.zetaUnr_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T14:33:48.866184+00:00
-- url     : https://prove2.me/submissions/0bddba64-6705-4b4a-978b-4ac734f4d5bb

import Definitions.hex_ac.hex_1c.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitLoc
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_9e.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PowDvdOfHermMatEq
import Definitions.hex_22.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyDeepSubset
import Definitions.hex_d7.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormLeOfCompleteHomogeneousLe
import Definitions.hex_22.hex_0b.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_UpperProjectionInverseTransposeRightInverse
import Theorems.hex_9f.hex_55.Thm_PositivityTheory_ThK_SplitLoc_Unr_wt_of_mem
import Theorems.hex_cc.hex_38.Thm_PositivityTheory_ThK_SplitLoc_Unr_Jm_mul_right
import Theorems.hex_37.hex_bb.Thm_PositivityTheory_ThK_SplitLoc_Unr_finsum_conv_shift
import Theorems.hex_f1.hex_50.Thm_PositivityTheory_ThK_SplitLoc_Unr_sb_mul_right
import Theorems.hex_e7.hex_d3.Thm_PositivityTheory_ThK_SplitLoc_Unr_zCoeff_of_shift
import Theorems.hex_51.hex_17.Thm_PositivityTheory_ThK_SplitLoc_Unr_zetaUnr_eq_conv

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
  [MeasurableSpace k] [BorelSpace k]
namespace PositivityTheory.ThK.SplitLoc.Unr
theorem _root_.solution {ϖ : kˣ} (hϖ : IsUnif ϖ) {ν : kˣ →* ℂˣ} (hν : IsUnram ν) (n d : ℕ)
    {φ : Matrix (Fin n) (Fin n) k → ℂ} (hφ : φ ∈ SB _) (g₁ : GL (Fin n) k) :
    zetaUnr n d ϖ ν (fun x => φ (x * g₁.val)) = (wt d ν g₁)⁻¹ * zetaUnr n d ϖ ν φ := by
  rw [zetaUnr_eq_conv, zetaUnr_eq_conv, zCoeff_of_shift hϖ hν d hφ (sb_mul_right hφ g₁) (Jm_mul_right φ g₁),
    finsum_conv_shift, wt_of_mem hϖ hν d (m := ord k (gdet g₁)) rfl]
end PositivityTheory.ThK.SplitLoc.Unr
