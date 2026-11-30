-- Prove2me | solution 1 for Formalism.L2.SG.FourParts.inSF_of_isIdF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:12:06.541552+00:00
-- url     : https://prove2.me/submissions/066b45dd-febe-40fe-a034-e9aaab85b6b6

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_0a.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_IdCell
import Definitions.hex_6f.hex_90.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_FourParts
import Theorems.hex_5c.hex_7d.Thm_Formalism_L2_SG_FourParts_e_mem_Xflag
import Theorems.hex_eb.hex_e9.Thm_Formalism_L2_SG_FourParts_z_mem_orth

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
namespace Formalism.L2.SG.FourParts
theorem _root_.solution (Λ : Submodule (𝓞 E) S.V) {T T' : E} {F : LFlag S r T} {F' : LFlag S r T'}
    (h : IsIdF Λ F F') : InSF F F' := by
  obtain ⟨n, hn, he, hz⟩ := h
  refine ⟨fun a => ?_, ?_⟩
  · rw [← he a]
    exact hn.2.1 a.val _ (e_mem_Xflag F a)
  · have e : F'.fl.z - F.fl.z = (n F.fl.z - F.fl.z) - (n F.fl.z - F'.fl.z) := by abel
    rw [e]
    exact Submodule.sub_mem _ (hn.2.2 _ (z_mem_orth F)) hz
end Formalism.L2.SG.FourParts
