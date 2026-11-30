-- Prove2me | solution 1 for GroundTheory.PAdicHodge.coe_untilt_iterate_pow_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:43:36.928133+00:00
-- url     : https://prove2.me/submissions/098cf259-4c52-4a77-b06d-4c33056750d1

import Mathlib
import Definitions.hex_5c.hex_c6.Def_GroundTheory_PAdicHodge_BStPeriod
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_79.hex_3a.Def_GroundTheory_PAdicHodge_WAKummerEps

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
open Ideal WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "φi" => RingEquiv.symm (_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p)
attribute [local instance] GroundTheory.PAdicHodge.instNeZeroPowPrime
namespace GroundTheory.PAdicHodge
theorem _root_.solution {ε : 𝒪♭} (hε : PreTilt.untilt ε = 1) (n : ℕ) :
    ((PreTilt.untilt (φi^[n] ε) : 𝒪) : ℂ_[p]) ^ p ^ n = 1 := by
  rw [← SubmonoidClass.coe_pow, untilt_iterate_pow_eq_one hε, OneMemClass.coe_one]
end GroundTheory.PAdicHodge
