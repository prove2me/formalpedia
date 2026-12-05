-- Prove2me | solution 1 for P2M_CrystallineSemistableComparison_HT_constant_weight_sum_bound_toJ___f22f10d951b9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T22:54:07.588206+00:00
-- url     : https://prove2.me/submissions/897688df-1a7f-4947-8783-a93bc042c12d

import Mathlib
import Definitions.hex_d9.hex_18.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsFirstChernClassInFamily
import Definitions.hex_46.hex_ba.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LogarithmicDerivatives_CrystallineFirstChernExistsUnique
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_22.hex_ce.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Zar2
import Definitions.hex_9f.hex_4f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsFirstChernJBaseChange
import Theorems.hex_d4.hex_3a.Thm_CrystallineSemistableComparison_HT_constant_weight_sum_bound_span_zero
import Theorems.hex_b4.hex_83.Thm_GlobalTheory_CompanionTheory_NlZar_sq_surj
import Theorems.hex_49.hex_a4.Thm_GroundTheory_LocalField_WeilGroup_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.HT CrystallineSemistableComparison.HT.constant_weight_sum_bound
open CH Pb GlobalTheory.CompanionTheory
variable {b : Base} {L : b.Fun} {Λ : Type} [CommRing Λ] (c : Λ →+* b.R)
namespace CrystallineSemistableComparison.HT.constant_weight_sum_bound
theorem _root_.solution (Q : ObjectProperty (Thick L)) (T : Q.FullSubcategory) : Function.Bijective ((toJ c Q).τ T) := by
  refine ⟨fun x y e => ?_, fun y => ?_⟩
  · have h := Ideal.Quotient.eq.1 (congrArg Subtype.val e)
    change _ ∈ (⊥ : Ideal _) ⊔ (IdF.span (sP Q).A (0 : b.R)).S T at h
    rw [span_zero, sup_bot_eq, Ideal.mem_bot, sub_eq_zero] at h
    exact Subtype.ext h
  · obtain ⟨y, hy, rfl⟩ := sq_surj _ _ y
    have hy' := hy
    change _ ∈ (sFil Q 1).S T ⊔ (IdF.span (sP Q).A (0 : b.R)).S T at hy'
    rw [span_zero, sup_bot_eq] at hy'
    exact ⟨⟨y, hy'⟩, rfl⟩
end CrystallineSemistableComparison.HT.constant_weight_sum_bound
