-- Prove2me | solution 1 for GroundTheory.PAdicHodge.kummerCocycle_eq_of_tiltGal_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:50:12.061131+00:00
-- url     : https://prove2.me/submissions/75c2db99-c6c8-4206-9e4f-c65a08d1f9f5

import Mathlib
import Definitions.hex_5c.hex_c6.Def_GroundTheory_PAdicHodge_BStPeriod
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_79.hex_3a.Def_GroundTheory_PAdicHodge_WAKummerEps
import Theorems.hex_70.hex_ae.Thm_GroundTheory_PAdicHodge_epsPow_injective
import Theorems.hex_0b.hex_d6.Thm_GroundTheory_PAdicHodge_tilt_mul_left_cancel
import Theorems.hex_95.hex_fb.Thm_GroundTheory_PAdicHodge_tiltGal_eq_mul_epsPow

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
      σ • ((PreTilt.untilt x : 𝒪) : ℂ_[p]) = ((PreTilt.untilt x : 𝒪) : ℂ_[p])) {σ : Gal(PadicAlgCl p/K)} {a : ℤ_[p]}
    (h : tiltGal σ x = x * epsPow hε a) : kummerCocycle hε hζ hx hfix σ = a :=
  epsPow_injective hε hζ (tilt_mul_left_cancel hx ((tiltGal_eq_mul_epsPow hε hζ hx hfix σ).symm.trans h))
end GroundTheory.PAdicHodge
