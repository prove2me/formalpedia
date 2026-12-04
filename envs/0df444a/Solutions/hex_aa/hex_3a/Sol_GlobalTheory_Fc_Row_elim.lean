-- Prove2me | solution 1 for GlobalTheory.Fc.Row.elim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:31:35.661182+00:00
-- url     : https://prove2.me/submissions/f215bd60-f901-4e2b-aa18-9f5ace40f7f8

import Mathlib
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RationalRootsDef
import Definitions.hex_30.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FamilyClassSevenDutiesAndStableLattices
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_87.hex_10.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_Scales
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Theorems.hex_13.hex_1a.Thm_GlobalTheory_Fc_pick_isSel
import Theorems.hex_2a.hex_20.Thm_P2M_GlobalTheory_Fc_QOf__8a7634e31c53

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Fc
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top
variable {Bd : BdT} (Q : V4.Slot) (Lk : LkT Bd)
variable {Q Lk}
namespace GlobalTheory.Fc
namespace Row
theorem _root_.solution {H : ∀ 𝒜 : FamClass, RawSel Bd 𝒜 → Prop} (hx : ExB Q Lk) (h : Row Q Lk H) :
    ∃ E : Par → BdP Bd, (EvP fun κ K => ∀ β : BPt K, β.Is Q → QOf Q Lk E κ β.D β.O) ∧ H (cls Q Lk E) (pick Q Lk E) :=
  let ⟨E, e, h⟩ := h; ⟨E, QOf₂ hx e, h _ _ (pick_isSel Q Lk E)⟩
end Row
end GlobalTheory.Fc
