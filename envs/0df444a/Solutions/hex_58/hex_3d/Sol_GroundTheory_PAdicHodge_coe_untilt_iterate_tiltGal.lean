-- Prove2me | solution 1 for GroundTheory.PAdicHodge.coe_untilt_iterate_tiltGal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:09:43.473176+00:00
-- url     : https://prove2.me/submissions/d7dfde36-41af-4cea-a124-0cfa39fbad4e

import Mathlib
import Definitions.hex_5c.hex_c6.Def_GroundTheory_PAdicHodge_BStPeriod
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_79.hex_3a.Def_GroundTheory_PAdicHodge_WAKummerEps
import Theorems.hex_93.hex_10.Thm_GroundTheory_PAdicHodge_AInf_coe_untilt_gal
import Theorems.hex_a1.hex_98.Thm_GroundTheory_PAdicHodge_preTiltMap_iterate_frobSymm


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
theorem _root_.solution (σ : Gal(PadicAlgCl p/K)) (x : 𝒪♭) (n : ℕ) :
    ((PreTilt.untilt (φi^[n] (tiltGal σ x)) : 𝒪) : ℂ_[p]) =
      σ • ((PreTilt.untilt (φi^[n] x) : 𝒪) : ℂ_[p]) := by
  rw [tiltGal, ← preTiltMap_iterate_frobSymm, AInf.coe_untilt_gal]
end GroundTheory.PAdicHodge
