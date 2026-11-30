-- Prove2me | solution 1 for Formalism.L2.G.instRec_fill
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:08:15.246187+00:00
-- url     : https://prove2.me/submissions/22f2049b-b929-42fb-ba2a-5d346b9ef022

import Definitions.hex_83.hex_13.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_ExistsPowOrbRep
import Definitions.hex_b4.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_DefsInst
import Definitions.hex_09.hex_86.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_InstRecFillG
import Theorems.hex_d7.hex_71.Thm_Formalism_L2_G_cutJ_of_mem
import Theorems.hex_8b.hex_5d.Thm_Formalism_MainNotions_Inhab_eq_tauOf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.G Formalism.MainNotions.Inhab
variable {D : D7}
namespace Formalism.L2.G
theorem _root_.solution (L : SizeData₂ D) (K : Consts) (Ce : ℝ) :
    ∀ j ∈ SizeData₂.lifts D, ∀ (τ : D.what₂.Tau) (z : Bool × HH D), (D.eTau τ : D.R.GG) = plGG D z →
      fill (instRec L K Ce) (bL L) j z = wj D j τ := by
  intro j hj τ z h
  rw [eq_tauOf D τ z h]
  show _ + offRec L j z = _
  unfold offRec
  rw [cutJ_of_mem hj]
  ring
end Formalism.L2.G
