-- Prove2me | solution 1 for Formalism.L2.SG.Saturated.sat_famOf_compl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T07:19:41.067785+00:00
-- url     : https://prove2.me/submissions/7c9c82bb-4db2-48a2-9f9d-d72dee7f63b4

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Theorems.hex_02.hex_c7.Thm_Formalism_L2_SG_Saturated_mem_famOf_mk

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
theorem _root_.solution {Q : LFlag S r T' → Prop} (hQ : Inv Λ F Q) (hF : QFun Λ F P Q) :
    IsSat Λ F P (famOf Λ F P Q)ᶜ := by
  intro β x h hx
  rw [Set.mem_compl_iff, mem_famOf_mk hF] at hx ⊢
  exact fun hq => hx ((hQ β x.1).mp hq)
end Formalism.L2.SG.Saturated
