-- Prove2me | solution 1 for GroundTheory.PAdicHodge.iterate_frobSymm_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:43:08.063034+00:00
-- url     : https://prove2.me/submissions/05a99bbd-429f-43c3-bab8-b366de3178e2

import Mathlib
import Definitions.hex_03.hex_eb.Def_GroundTheory_PAdicHodge_UntiltFrobeniusEquivSymmEpsilonNeOne
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Theorems.hex_2c.hex_59.Thm_GroundTheory_PAdicHodge_iterate_frobSymm_mul
import Theorems.hex_01.hex_17.Thm_GroundTheory_PAdicHodge_iterate_frobSymm_one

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
variable {p : ℕ} [Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝕎𝒪♭" => WittVector p (PreTilt (normInteger ℂ_[p]) p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔪" => maximalIdeal (BDeRhamPlus (normInteger ℂ_[p]) p)
local notation "φi" => RingEquiv.symm (_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p)
namespace GroundTheory.PAdicHodge
theorem _root_.solution (x : 𝒪♭) (m n : ℕ) : φi^[n] (x ^ m) = (φi^[n] x) ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, iterate_frobSymm_one]
  | succ m ih => rw [pow_succ, iterate_frobSymm_mul, ih, pow_succ]
end GroundTheory.PAdicHodge
