-- Prove2me | solution 1 for Formalism.L2.SG.FourParts.isInS_of_isIdT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:21:51.433821+00:00
-- url     : https://prove2.me/submissions/063536b6-dab3-45fc-ba13-bf5ef50094b7

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_0a.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_IdCell
import Definitions.hex_6f.hex_90.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_FourParts
import Theorems.hex_a4.hex_16.Thm_Formalism_L2_SG_FourParts_inSF_of_isIdF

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.FourParts
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable (Λ : Submodule (𝓞 E) S.V) {T T' : E} (F : LFlag S r T) (P : LFlag S r T' → Prop)
variable {Λ F P}
namespace Formalism.L2.SG.FourParts
theorem _root_.solution {t : TermQ Λ F P} (h : IsIdT Λ F P t) : IsInS Λ F P t := by
  obtain ⟨F', hr, hid⟩ := h
  exact ⟨F', hr, inSF_of_isIdF Λ hid⟩
end Formalism.L2.SG.FourParts
