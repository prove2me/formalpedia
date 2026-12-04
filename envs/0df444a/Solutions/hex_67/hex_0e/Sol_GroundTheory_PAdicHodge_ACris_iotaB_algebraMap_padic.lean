-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.iotaB_algebraMap_padic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T15:19:56.187173+00:00
-- url     : https://prove2.me/submissions/75fbd858-6750-49da-9ad3-33f04f37786b

import Mathlib
import Definitions.hex_49.hex_3c.Def_GroundTheory_PAdicHodge_FundamentalSeqFixed
import Definitions.hex_bb.hex_4b.Def_GroundTheory_PAdicHodge_FundamentalSeqBCris
import Theorems.hex_20.hex_5d.Thm_GroundTheory_PAdicHodge_ACris_algebraMap_padic_bCris
import Theorems.hex_0a.hex_3c.Thm_GroundTheory_PAdicHodge_ACris_iotaB_algebraMap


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
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
set_option maxHeartbeats 1600000
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution (q : ℚ_[p]) :
    iotaB hε hζ (algebraMap ℚ_[p] (BCris hε) q) = algebraMap ℚ_[p] 𝔹dR q := by
  rw [algebraMap_padic_bCris, iotaB_algebraMap, iotaPlus_algebraMap_padic,
    ← IsScalarTower.algebraMap_apply]
end GroundTheory.PAdicHodge.ACris
