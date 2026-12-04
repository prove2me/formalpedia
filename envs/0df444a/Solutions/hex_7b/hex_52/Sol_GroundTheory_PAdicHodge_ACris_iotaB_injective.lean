-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.iotaB_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:50:21.827262+00:00
-- url     : https://prove2.me/submissions/6e3d403d-a7a6-4248-a32a-0c94aebfbd0c

import Mathlib
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Definitions.hex_a8.hex_16.Def_GroundTheory_PAdicHodge_BCrisRegular
import Theorems.hex_ae.hex_b6.Thm_GroundTheory_PAdicHodge_awayLift_injective
import Theorems.hex_43.hex_16.Thm_GroundTheory_PAdicHodge_ACris_iotaPlus_injective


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
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution : Function.Injective (iotaB hε hζ) :=
  awayLift_injective _ (isUnit_iotaPlus_periodT hε hζ) ((IsFractionRing.injective 𝔹 𝔹dR).comp
    (iotaPlus_injective (K := ℂ_[p]) (p := p)))
end GroundTheory.PAdicHodge.ACris
