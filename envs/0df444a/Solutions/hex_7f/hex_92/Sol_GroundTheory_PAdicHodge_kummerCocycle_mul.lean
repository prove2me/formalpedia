-- Prove2me | solution 1 for GroundTheory.PAdicHodge.kummerCocycle_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:16:45.736011+00:00
-- url     : https://prove2.me/submissions/fa8c1ba6-2dd2-495b-aa35-302f78ec8076

import Mathlib
import Definitions.hex_5c.hex_c6.Def_GroundTheory_PAdicHodge_BStPeriod
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_79.hex_3a.Def_GroundTheory_PAdicHodge_WAKummerEps
import Theorems.hex_54.hex_ce.Thm_GroundTheory_PAdicHodge_epsPow_add
import Theorems.hex_64.hex_3a.Thm_GroundTheory_PAdicHodge_tiltGal_mul
import Theorems.hex_42.hex_84.Thm_GroundTheory_PAdicHodge_tiltGal_epsPow
import Theorems.hex_95.hex_fb.Thm_GroundTheory_PAdicHodge_tiltGal_eq_mul_epsPow
import Theorems.hex_b8.hex_c8.Thm_GroundTheory_PAdicHodge_kummerCocycle_eq_of_tiltGal_eq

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
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
namespace GroundTheory.PAdicHodge
theorem _root_.solution {ε : 𝒪♭} (hε : PreTilt.untilt ε = 1) (hζ : PreTilt.untilt (φi ε) ≠ 1) {x : 𝒪♭} (hx : x ≠ 0)
    (hfix : ∀ σ : Gal(PadicAlgCl p/K),
      σ • ((PreTilt.untilt x : 𝒪) : ℂ_[p]) = ((PreTilt.untilt x : 𝒪) : ℂ_[p])) (σ τ : Gal(PadicAlgCl p/K)) :
    kummerCocycle hε hζ hx hfix (σ * τ) =
      kummerCocycle hε hζ hx hfix σ + (cycloChar K σ : ℤ_[p]) * kummerCocycle hε hζ hx hfix τ := by
  apply kummerCocycle_eq_of_tiltGal_eq
  rw [tiltGal_mul, tiltGal_eq_mul_epsPow hε hζ hx hfix τ, map_mul,
    tiltGal_eq_mul_epsPow hε hζ hx hfix σ, tiltGal_epsPow, epsPow_add, mul_assoc]
end GroundTheory.PAdicHodge
