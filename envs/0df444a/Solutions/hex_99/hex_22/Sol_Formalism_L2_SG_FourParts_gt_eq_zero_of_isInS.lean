-- Prove2me | solution 1 for Formalism.L2.SG.FourParts.gt_eq_zero_of_isInS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:53:43.628294+00:00
-- url     : https://prove2.me/submissions/ff015e23-95b8-4d95-ae39-953d4f950f02

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_0a.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_IdCell
import Definitions.hex_6f.hex_90.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_FourParts
import Theorems.hex_ce.hex_d4.Thm_Formalism_L2_SG_FourParts_gval_eq_zero_of_inSF
import Theorems.hex_c5.hex_31.Thm_Formalism_L2_SG_TermDef_Gt_mk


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
theorem _root_.solution (hG : GFun Λ F P) (hT : star T = T) {t : TermQ Λ F P} (h : IsInS Λ F P t) :
    Gt Λ F P t = 0 := by
  obtain ⟨F', ⟨hP, hmk⟩, hin⟩ := h
  subst hmk
  rw [Gt_mk hG]
  exact gval_eq_zero_of_inSF hT hin
end Formalism.L2.SG.FourParts
