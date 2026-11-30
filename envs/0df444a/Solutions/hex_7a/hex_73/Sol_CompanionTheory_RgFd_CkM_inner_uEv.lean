-- Prove2me | solution 1 for CompanionTheory.RgFd.CkM.inner_uEv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:03:02.116072+00:00
-- url     : https://prove2.me/submissions/6ed6014a-e757-4fb1-9c54-f8f2e408e14e

import Definitions.hex_fc.hex_83.Def_CompanionTheory_RealGroups_FormalDegrees_ArchimedeanFormalDegrees_FormalDegreeFormula_ModelFunctionsMultiply
import Definitions.hex_c0.hex_5a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ModelTau
import Definitions.hex_df.hex_52.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Weight
import Definitions.hex_37.hex_f1.Def_CompanionTheory_RealGroups_FormalDegrees_ArchimedeanFormalDegrees_FormalDegreeFormula_CkModel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open CompanionTheory CompanionTheory.RgFd CompanionTheory.RgFd.CkM
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 ReciprocityTheory.ChartRestriction.DS.HW
variable {n : ℕ}
namespace CompanionTheory.RgFd.CkM
theorem _root_.solution {ε : Fin n → Bool} {m : Fin n → ℤ} (f : MV ε m) : ⟪uEv ε m, f⟫_ℂ = ev ε m f := by
  rw [uEv, InnerProductSpace.toDual_symm_apply]
  rfl
end CompanionTheory.RgFd.CkM
