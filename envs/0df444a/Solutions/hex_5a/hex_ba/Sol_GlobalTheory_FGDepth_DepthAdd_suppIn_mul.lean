-- Prove2me | solution 1 for GlobalTheory.FGDepth.DepthAdd.suppIn_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:21:47.988497+00:00
-- url     : https://prove2.me/submissions/6efeea4d-3498-49c9-b9bd-dd2ce35e71fd

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_c3.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupExpTwoSidedInverseUnique
import Definitions.hex_3d.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivAt0EqSumOfSubset
import Definitions.hex_c0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupDifferentialOperatorDepthEqIInfMonomiStatement
import Definitions.hex_82.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupOperatorDepthMulDisjointColumns

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.FGDepth
open GlobalTheory.FGDepth.DepthAdd
noncomputable section
variable {C : Type} [Field C] {σ : Type}
namespace GlobalTheory.FGDepth.DepthAdd
theorem _root_.solution {T : Set σ} {f g : MvPowerSeries σ C} (hf : SuppIn T f) (hg : SuppIn T g) :
    SuppIn T (f * g) := by
  classical
  intro α hα y hy
  rw [coeff_mul] at hα
  obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have h1 : coeff p.1 f ≠ 0 := left_ne_zero_of_mul hne
  have h2 : coeff p.2 g ≠ 0 := right_ne_zero_of_mul hne
  rw [← hp, Finsupp.mem_support_iff, Finsupp.add_apply] at hy
  by_cases h : p.1 y = 0
  · rw [h, zero_add] at hy
    exact hg _ h2 y (Finsupp.mem_support_iff.2 hy)
  · exact hf _ h1 y (Finsupp.mem_support_iff.2 h)
end GlobalTheory.FGDepth.DepthAdd
