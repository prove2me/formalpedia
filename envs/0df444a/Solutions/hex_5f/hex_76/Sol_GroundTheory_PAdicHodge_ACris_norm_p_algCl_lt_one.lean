-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.norm_p_algCl_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:48:07.819836+00:00
-- url     : https://prove2.me/submissions/25c5066f-467f-4ee3-8eaa-1ba635fc1436

import Mathlib
import Definitions.hex_30.hex_74.Def_GroundTheory_PAdicHodge_BCrisNewtonKey
import Definitions.hex_55.hex_8c.Def_GroundTheory_PAdicHodge_BCrisNewtonFrac
import Theorems.hex_d3.hex_17.Thm_GroundTheory_PAdicHodge_ACris_inv_p_lt_one
import Theorems.hex_0e.hex_c0.Thm_GroundTheory_PAdicHodge_ACris_norm_p_algCl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
open _root_.WittVector Polynomial
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution : ‖(p : PadicAlgCl p)‖ < 1 := by
  rw [norm_p_algCl]; exact inv_p_lt_one
end GroundTheory.PAdicHodge.ACris
