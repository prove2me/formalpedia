-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.exists_iotaB_mul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:12:49.931412+00:00
-- url     : https://prove2.me/submissions/b549a90c-a901-482a-b483-56d160402cd9

import Mathlib
import Definitions.hex_55.hex_8c.Def_GroundTheory_PAdicHodge_BCrisNewtonFrac
import Definitions.hex_a8.hex_16.Def_GroundTheory_PAdicHodge_BCrisRegular
import Definitions.hex_e5.hex_87.Def_GroundTheory_PAdicHodge_BCrisNewton
import Theorems.hex_85.hex_b4.Thm_GroundTheory_PAdicHodge_exists_mul_eq_of_away_away
import Theorems.hex_bd.hex_0e.Thm_GroundTheory_PAdicHodge_ACris_natCast_p_ne_zero_bdR
import Theorems.hex_0a.hex_3c.Thm_GroundTheory_PAdicHodge_ACris_iotaB_algebraMap
import Theorems.hex_0d.hex_91.Thm_GroundTheory_PAdicHodge_ACris_iotaPlus_algebraMap
import Theorems.hex_e3.hex_e2.Thm_GroundTheory_PAdicHodge_ACris_iota_periodT
import Theorems.hex_bf.hex_7c.Thm_GroundTheory_PAdicHodge_fontaineT_ne_zero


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
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
set_option maxHeartbeats 1600000
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution (u : BCris hε) : ∃ w s : ACris ℂ_[p] p, s ≠ 0 ∧
    iotaB hε hζ u * algebraMap 𝔹 𝔹dR (iota ℂ_[p] p s) = algebraMap 𝔹 𝔹dR (iota ℂ_[p] p w) := by
  obtain ⟨w, n, m, h⟩ := exists_mul_eq_of_away_away (iota ℂ_[p] p) (iotaPlus ℂ_[p] p)
    (fun a => iotaPlus_algebraMap a) (algebraMap 𝔹 𝔹dR) (iotaB hε hζ) (fun x => iotaB_algebraMap hε hζ x) u
  have e : iotaPlus ℂ_[p] p (algebraMap (ACris ℂ_[p] p) (BCrisPlus ℂ_[p] p) (periodT hε)) ^ n *
      iota ℂ_[p] p (p : ACris ℂ_[p] p) ^ m = iota ℂ_[p] p (periodT hε ^ n * (p : ACris ℂ_[p] p) ^ m) := by
    rw [iotaPlus_algebraMap, map_mul, map_pow, map_pow]
  rw [e] at h
  refine ⟨w, periodT hε ^ n * (p : ACris ℂ_[p] p) ^ m, fun h0 => ?_, h⟩
  have := congrArg (iota ℂ_[p] p) h0
  rw [map_mul, map_pow, map_pow, iota_periodT, map_natCast, map_zero] at this
  exact mul_ne_zero (pow_ne_zero _ (fontaineT_ne_zero hε hζ)) (pow_ne_zero _ natCast_p_ne_zero_bdR) this
end GroundTheory.PAdicHodge.ACris
