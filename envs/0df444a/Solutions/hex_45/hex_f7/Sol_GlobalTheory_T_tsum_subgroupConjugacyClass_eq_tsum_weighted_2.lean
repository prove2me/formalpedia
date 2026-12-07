-- Prove2me | solution 2 for GlobalTheory.T.tsum_subgroupConjugacyClass_eq_tsum_weighted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:25:37.153776+00:00
-- url     : https://prove2.me/submissions/8e368574-339b-41d8-8ef9-73727886c455

import Mathlib
import Definitions.hex_18.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TsumSubgroupConjugacyClassEqTsumWeighted
import Mathlib
import Definitions.hex_9c.hex_fc.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_NonFieldTypeVanishing
import Definitions.hex_81.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TsumSubgroupConjugacyClassEqTsumWeightedStatement
import Theorems.hex_3d.hex_e1.Thm_GlobalTheory_Twist_ClassSumReindex_tsum_ratClass_eq_tsum_weighted


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (H : Type) [Group H] (Γ : Subgroup H) (γ : H), γ ∈ Γ → ∀ (α : H → ℝ≥0∞), (∀ y, ∑' h : Γ.subgroupOf (cent γ), α (((h : cent γ) : H) * y) = 1) → ∀ (G : H → ℝ≥0∞) (x : H), ∑' δ : GlobalTheory.IndefiniteRowSideFullHecke.NonFieldTypeVanishingAlt.ratClass Γ γ, G (x⁻¹ * δ * x) = ∑' g : Γ, α ((g : H) * x) * G (((g : H) * x)⁻¹ * γ * ((g : H) * x)) := by
  first | exact @GlobalTheory.Twist.ClassSumReindex.tsum_ratClass_eq_tsum_weighted | exact GlobalTheory.Twist.ClassSumReindex.tsum_ratClass_eq_tsum_weighted | (intros; apply GlobalTheory.Twist.ClassSumReindex.tsum_ratClass_eq_tsum_weighted <;> assumption)
end _root_.GlobalTheory.T
