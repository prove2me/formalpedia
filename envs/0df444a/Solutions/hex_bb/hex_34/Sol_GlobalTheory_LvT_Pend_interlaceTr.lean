-- Prove2me | solution 1 for GlobalTheory.LvT.Pend.interlaceTr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:12:55.742961+00:00
-- url     : https://prove2.me/submissions/3fa33667-15f2-456a-bce6-bb9c44883c80

import Mathlib
import Definitions.hex_d2.hex_74.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelChainSharpColumnValuationOwnChainIff
import Definitions.hex_74.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsBranchingCoordinatesIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT
open Formalism.BasicNotions Classical NumberField
open Formalism.MainNotions.product_first_zeroth_parts (Ow tops wsum ten blk nfAll CSpan IntSpan Nm_succ wSh cTw)
variable {D : D7} {u : D.what₂.Word}
variable {X : Ch D u}
namespace GlobalTheory.LvT
namespace Pend
theorem _root_.solution (P : Pend X) (τ : D.what₂.Tau) :
    Formalism.MainNotions.PrimeDegreeVariant.Interlace (Nm_succ D.R) (lamTr X τ) (sgTr X τ) := by
  have h := P.interlace
  unfold Formalism.BasicNotions.MemberForms.SgInterlace at h
  unfold Formalism.MainNotions.PrimeDegreeVariant.Interlace lamTr sgTr
  intro i
  obtain ⟨h1, h2⟩ := h τ i
  exact ⟨sub_le_sub_right h1 _, sub_le_sub_right h2 _⟩
end Pend
end GlobalTheory.LvT
