-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.exists_phi_iterate_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:30:35.340879+00:00
-- url     : https://prove2.me/submissions/21b88e4b-119d-46ae-b118-62eb4cd75a7f

import Mathlib
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Definitions.hex_0a.hex_04.Def_GroundTheory_PAdicHodge_UnramifiedClosure
import Definitions.hex_2d.hex_ee.Def_GroundTheory_PAdicHodge_ACrisFrobFixed
import Theorems.hex_d8.hex_f1.Thm_GroundTheory_PAdicHodge_ACris_exists_phi_eq
import Theorems.hex_7a.hex_48.Thm_GroundTheory_PAdicHodge_ACris_phi_algebraMap
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxSynthPendingDepth 1
set_option maxHeartbeats 1600000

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
open _root_.WittVector
open GroundTheory.PAdicHodge.ACris
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p]
local notation "𝒪" => normInteger K
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "θ" => fontaineTheta (normInteger K) p
local notation "𝔸" => Localization.Away (p : AInf K p)
local notation "φ" => WittVector.frobeniusEquiv p (PreTilt (normInteger K) p)
variable [CharZero K]
set_option maxHeartbeats 1600000
theorem solution (n : ℕ) (y : ACris K p) :
    ∃ w : AInf K p, ∃ z : ACris K p,
      (phi K p)^[n] y = algebraMap (AInf K p) (ACris K p) w + (p : ACris K p) ^ n * z := by
  induction n with
  | zero => exact ⟨0, y, by rw [Function.iterate_zero_apply, map_zero, pow_zero, one_mul, zero_add]⟩
  | succ n ih =>
    obtain ⟨w, z, e⟩ := ih
    obtain ⟨w', z', e'⟩ := exists_phi_eq (K := K) z
    refine ⟨φ w + (p : AInf K p) ^ n * w', z', ?_⟩
    rw [Function.iterate_succ_apply', e, map_add, map_mul, map_pow, map_natCast, phi_algebraMap, e',
      map_add, map_mul, map_pow, map_natCast, mul_add, ← add_assoc, ← mul_assoc, ← pow_succ]
