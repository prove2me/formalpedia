-- Prove2me | solution 1 for Formalism.L2.SG.Saturated.sat_feqF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:09:36.509135+00:00
-- url     : https://prove2.me/submissions/97175b8c-3f49-4c88-b7ad-b9d818b89472

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Theorems.hex_a8.hex_46.Thm_Formalism_L2_SG_Saturated_inv_of_isoInv
import Theorems.hex_9c.hex_cb.Thm_Formalism_L2_SG_Saturated_sat_famOf
import Theorems.hex_4e.hex_4d.Thm_Formalism_L2_SG_Saturated_sat_famOf_compl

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Saturated
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {T T' : E} {Λ : Submodule (𝓞 E) S.V} {F : LFlag S r T}
variable {P : LFlag S r T' → Prop}
namespace Formalism.L2.SG.Saturated
theorem _root_.solution (hI : FeqFIso S r) (hF : FeqFFun Λ F P) :
    IsSat Λ F P {t | IsFeqF Λ F P t} ∧ IsSat Λ F P {t | ¬ IsFeqF Λ F P t} := by
  exact ⟨sat_famOf (inv_of_isoInv (hI _ _)) hF, sat_famOf_compl (inv_of_isoInv (hI _ _)) hF⟩
end Formalism.L2.SG.Saturated
