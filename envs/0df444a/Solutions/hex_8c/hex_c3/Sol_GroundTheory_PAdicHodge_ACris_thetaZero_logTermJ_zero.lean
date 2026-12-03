-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.thetaZero_logTermJ_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:04:24.386087+00:00
-- url     : https://prove2.me/submissions/27e8b619-7e9a-4122-b763-be03316d4495

import Mathlib
import Definitions.hex_0b.hex_63.Def_GroundTheory_PAdicHodge_ACrisPhi
import Definitions.hex_4a.hex_6d.Def_GroundTheory_PAdicHodge_FundamentalSeqLog
import Theorems.hex_41.hex_51.Thm_GroundTheory_PAdicHodge_ACris_coe_logTermJ
import Theorems.hex_2c.hex_62.Thm_GroundTheory_PAdicHodge_ACris_coe_thetaZero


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
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p] [CharZero K]
local notation "𝒪" => normInteger K
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "θ" => fontaineTheta (normInteger K) p
local notation "𝔸" => Localization.Away (p : AInf K p)
local notation "𝔭" => Ideal.span {(p : ACris K p)}
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {x : AInf K p} (hx : x ∈ pdIdeal K p) :
    thetaZero K p (logTermJ hx 0) = θ x := by
  apply Subtype.ext
  rw [coe_thetaZero, coe_logTermJ, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, one_mul,
    zero_add, dpow_one, thetaAway_algebraMap]
end GroundTheory.PAdicHodge.ACris
