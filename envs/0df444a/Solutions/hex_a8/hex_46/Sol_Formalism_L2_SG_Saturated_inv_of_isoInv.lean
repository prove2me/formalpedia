-- Prove2me | solution 1 for Formalism.L2.SG.Saturated.inv_of_isoInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T07:05:40.69612+00:00
-- url     : https://prove2.me/submissions/b74bf7a8-2760-4967-8ebf-bdd899d7df46

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Theorems.hex_54.hex_2c.Thm_Formalism_L2_SG_Saturated_mapL_eq_self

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
namespace Formalism.L2.SG.Saturated
theorem _root_.solution {Q : Submodule (𝓞 E) S.V → LFlag S r T → LFlag S r T' → Prop} (hQ : IsoInv Q) :
    Inv Λ F (Q Λ F) := by
  intro β F'
  have h := hQ β.1 (AutF.isom β) Λ F F'
  rw [AutF.lam β, mapL_eq_self β.1 (AutF.isom β) F (mem_AutF.mp β.2).2.1 (mem_AutF.mp β.2).2.2] at h
  exact h
end Formalism.L2.SG.Saturated
