-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.phi_iterate_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:17:07.028571+00:00
-- url     : https://prove2.me/submissions/8136f2c6-ed19-469c-8088-c4b177637bb9

import Mathlib
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Definitions.hex_0a.hex_04.Def_GroundTheory_PAdicHodge_UnramifiedClosure
import Definitions.hex_2d.hex_ee.Def_GroundTheory_PAdicHodge_ACrisFrobFixed
import Theorems.hex_7a.hex_48.Thm_GroundTheory_PAdicHodge_ACris_phi_algebraMap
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
omit [CharZero K]
theorem solution (n : ℕ) (w : AInf K p) :
    (phi K p)^[n] (algebraMap (AInf K p) (ACris K p) w) =
      algebraMap (AInf K p) (ACris K p) ((φ ^ n) w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, phi_algebraMap, pow_succ', RingAut.mul_apply]
