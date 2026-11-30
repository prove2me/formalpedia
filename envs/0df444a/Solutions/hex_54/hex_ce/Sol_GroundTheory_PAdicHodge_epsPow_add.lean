-- Prove2me | solution 1 for GroundTheory.PAdicHodge.epsPow_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:59:28.044687+00:00
-- url     : https://prove2.me/submissions/ce0bbea8-4e62-4fc7-9dc4-3c32d20bae52

import Mathlib
import Definitions.hex_5c.hex_c6.Def_GroundTheory_PAdicHodge_BStPeriod
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_79.hex_3a.Def_GroundTheory_PAdicHodge_WAKummerEps
import Theorems.hex_2c.hex_59.Thm_GroundTheory_PAdicHodge_iterate_frobSymm_mul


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
theorem _root_.solution {ε : 𝒪♭} (hε : PreTilt.untilt ε = 1) (a b : ℤ_[p]) :
    epsPow hε (a + b) = epsPow hε a * epsPow hε b := by
  refine tilt_ext_untilt fun n => ?_
  rw [iterate_frobSymm_mul, map_mul, untilt_iterate_epsPow, untilt_iterate_epsPow,
    untilt_iterate_epsPow, ← pow_add, map_add]
  refine pow_eq_pow_of_mod_eq (untilt_iterate_pow_eq_one hε n) ?_
  rw [ZMod.val_add, Nat.mod_mod]
end GroundTheory.PAdicHodge
