-- Prove2me | solution 1 for CompanionTheory.RgFd.cK_eq_f0K
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:04:01.802019+00:00
-- url     : https://prove2.me/submissions/846d4160-12d5-4699-bffd-458792aa5a39

import Definitions.hex_50.hex_86.Def_CompanionTheory_RealGroups_FormalDegrees_ArchimedeanFormalDegrees_HlamStable
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_9a.hex_02.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Unique
import Definitions.hex_94.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KSchur
import Definitions.hex_62.hex_ef.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_RhoNSubNab
import Definitions.hex_fc.hex_83.Def_CompanionTheory_RealGroups_FormalDegrees_ArchimedeanFormalDegrees_FormalDegreeFormula_ModelFunctionsMultiply
import Theorems.hex_ca.hex_a0.Thm_CompanionTheory_RgFd_cK_transport

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped InnerProductSpace
open CompanionTheory CompanionTheory.RgFd
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 ReciprocityTheory.ChartRestriction.DS.HW
variable {n : ℕ}
namespace CompanionTheory.RgFd
theorem _root_.solution (hM : CkModel) (hT : CkTwist) {ε : Fin n → Bool} {Λ : Fin n → ℝ} (T : KType ε Λ)
    (m : Fin n → ℤ) (hm : NonnegDom ε m) (c : ℤ) (hΛ : ∀ a, Λ a = (m a : ℝ) + c) (k : KG ε) :
    cK T k = ‖f0K ε m k‖ := by
  obtain ⟨T', hT'⟩ := hT n ε _ (modelKType ε hm) c
  have e : (fun a => ((m a : ℝ)) + (c : ℝ)) = Λ := funext fun a => (hΛ a).symm
  subst e
  rw [cK_transport T T' k, hT' k, hM n ε m hm k]
end CompanionTheory.RgFd
