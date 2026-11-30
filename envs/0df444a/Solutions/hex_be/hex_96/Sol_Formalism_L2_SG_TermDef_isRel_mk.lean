-- Prove2me | solution 1 for Formalism.L2.SG.TermDef.isRel_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T06:25:15.467003+00:00
-- url     : https://prove2.me/submissions/0a6ceb99-0bfc-4edb-a528-895f1a4d3f2d

import Mathlib
import Definitions.hex_de.hex_6a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FlagEEqHyperbolic
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Theorems.hex_fe.hex_f4.Thm_Formalism_L2_SG_TermDef_const_of_mk
import Theorems.hex_68.hex_90.Thm_Formalism_L2_SG_TermDef_rep_mk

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermDef
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable (Λ : Submodule (𝓞 E) S.V) {T T' : E} (F : LFlag S r T) (P : LFlag S r T' → Prop)
variable {Λ F P}
namespace Formalism.L2.SG.TermDef
theorem _root_.solution (K : Type) [Field K] [Algebra K E] (hR : RelFun Λ F P K) (x : Carrier P) :
    IsRel Λ F P K (mk Λ F P x) ↔ Relevant K F.fl x.1.fl := by
  unfold IsRel
  constructor
  · rintro ⟨F', ⟨h, e⟩, hr⟩
    have e' := const_of_mk (fun y : Carrier P => Relevant K F.fl y.1.fl) (fun a b r => propext (hR a b r)) e
    exact cast e' hr
  · intro hr
    exact ⟨x.1, rep_mk x, hr⟩
end Formalism.L2.SG.TermDef
