-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.iotaB_aInfToBCris
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:20:05.895685+00:00
-- url     : https://prove2.me/submissions/0ecf3132-09ca-49cd-9d63-3d1c07c3f131

import Mathlib
import Definitions.hex_10.hex_d2.Def_GroundTheory_PAdicHodge_BCrisEigenFixed
import Definitions.hex_92.hex_3d.Def_GroundTheory_PAdicHodge_BCrisEigenMaps
import Theorems.hex_0a.hex_3c.Thm_GroundTheory_PAdicHodge_ACris_iotaB_algebraMap
import Theorems.hex_0d.hex_91.Thm_GroundTheory_PAdicHodge_ACris_iotaPlus_algebraMap
import Theorems.hex_29.hex_5f.Thm_GroundTheory_PAdicHodge_ACris_iota_algebraMap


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
include hζ
set_option maxHeartbeats 1600000
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution (w : AInf ℂ_[p] p) :
    iotaB hε hζ (aInfToBCris hε w) =
      algebraMap 𝔹 𝔹dR (wittToBDeRhamPlus (normInteger ℂ_[p]) p w) :=
  (iotaB_algebraMap hε hζ _).trans (congrArg _ ((iotaPlus_algebraMap _).trans (iota_algebraMap w)))
end GroundTheory.PAdicHodge.ACris
