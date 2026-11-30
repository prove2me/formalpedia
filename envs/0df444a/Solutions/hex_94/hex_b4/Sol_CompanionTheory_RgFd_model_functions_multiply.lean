-- Prove2me | solution 1 for CompanionTheory.RgFd.model_functions_multiply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:17:46.918263+00:00
-- url     : https://prove2.me/submissions/d4e48f65-bfe5-4d33-95d9-d2a2edc2b177

import Definitions.hex_fc.hex_83.Def_CompanionTheory_RealGroups_FormalDegrees_ArchimedeanFormalDegrees_FormalDegreeFormula_ModelFunctionsMultiply
import Definitions.hex_28.hex_43.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ModelTwist
import Definitions.hex_7b.hex_f2.Def_CompanionTheory_RealGroups_FormalDegrees_ArchimedeanFormalDegrees_FormalDegreeFormula_CkTwist
import Theorems.hex_20.hex_37.Thm_CompanionTheory_RgFd_mexp_add
import Theorems.hex_97.hex_1c.Thm_ReciprocityTheory_ChartRestriction_DS_HW_mexp_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped InnerProductSpace
open CompanionTheory CompanionTheory.RgFd
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 ReciprocityTheory.ChartRestriction.DS.HW
variable {n : ℕ}
namespace CompanionTheory.RgFd
theorem _root_.solution : ModelFunctionsMultiply := by
  intro n ε m₁ m₂ h₁ h₂ k
  unfold f0K f0
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [mexp_add, Int.toNat_add (mexp_nonneg ε h₁ a) (mexp_nonneg ε h₂ a), pow_add]
end CompanionTheory.RgFd
