-- Prove2me | solution 1 for PI.NRL.e_mem_Xflag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:10:35.029147+00:00
-- url     : https://prove2.me/submissions/eae6c0c6-e375-4a27-bc10-a65fe98f4d7c

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_13.hex_34.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_TvMapApply
import Definitions.hex_04.hex_19.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_ExistsMulEqOneAddSmulOfRowsGe
import Definitions.hex_f0.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_ActsByFrameAct

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.NRL
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
variable {r : ℕ} {T : E}
namespace PI.NRL
theorem _root_.solution (F : LFlag S r T) (a : Fin r) (j : ℕ) (h : a.val < j) : F.fl.e a ∈ Xflag F j := by
  show F.fl.e a ∈ Submodule.span E (F.fl.e '' {i | i.1 < j})
  exact Submodule.subset_span ⟨a, h, rfl⟩
end PI.NRL
