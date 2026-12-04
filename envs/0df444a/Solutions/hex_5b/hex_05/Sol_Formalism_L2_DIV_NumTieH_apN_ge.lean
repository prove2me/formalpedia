-- Prove2me | solution 1 for Formalism.L2.DIV.NumTieH.apN_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T15:23:15.096191+00:00
-- url     : https://prove2.me/submissions/2f56c50f-01bb-4923-bcbb-58c9d6abf43f

import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Definitions.hex_5f.hex_7c.Def_Formalism_SharpRestriction_Divisibility_HookProducts_HookProd
import Definitions.hex_d6.hex_bf.Def_Formalism_LocalToGlobal_Divisibility_RecBridgeNum
import Theorems.hex_08.hex_bd.Thm_Formalism_L2_DIV_NumTieH_aPlusQ_one_le
import Theorems.hex_4d.hex_e7.Thm_Formalism_L2_DIV_NumTieH_apN_cast

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.NumTieH
open Formalism.BasicNotions Formalism.L2.DIV Formalism.MainNotions.G
variable (D : D7) (L : SizeData₂ D) (Del h0 : ℕ)
namespace Formalism.L2.DIV.NumTieH
theorem _root_.solution {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ D.R.m) (z : Bool × HH D) {i : ℕ} (hi : i < (D.R.sigW j).1) :
    1 ≤ (ofRecord D L Del h0).apN j z i := by
  have e := apN_cast D L Del h0 h1 hj z hi
  have h := aPlusQ_one_le D h1 hj (tauPl D z) hi
  have : (1 : ℝ) ≤ (((ofRecord D L Del h0).apN j z i : ℕ) : ℝ) := by
    rw [e]; unfold DV.aPlus; exact_mod_cast h
  exact_mod_cast this
end Formalism.L2.DIV.NumTieH
