-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.exists_mul_pow_eq_of_away
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:48:21.552022+00:00
-- url     : https://prove2.me/submissions/1a013fc7-dc08-4f07-939d-87eab08fb2aa

import Mathlib
import Definitions.hex_30.hex_74.Def_GroundTheory_PAdicHodge_BCrisNewtonKey
import Definitions.hex_55.hex_8c.Def_GroundTheory_PAdicHodge_BCrisNewtonFrac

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
theorem _root_.solution {R B : Type*} [CommRing R] [CommRing B] {r : R} (g : R →+* B)
    (f : Localization.Away r →+* B) (hfg : ∀ a, f (algebraMap R _ a) = g a)
    (x : Localization.Away r) : ∃ (w : R) (n : ℕ), f x * g r ^ n = g w := by
  obtain ⟨n, w, hw⟩ := IsLocalization.Away.surj r x
  refine ⟨w, n, ?_⟩
  have := congrArg f hw
  rwa [map_mul, map_pow, hfg, hfg] at this
end GroundTheory.PAdicHodge.ACris
