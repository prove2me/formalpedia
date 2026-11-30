-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.log_one_add_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:40:38.851557+00:00
-- url     : https://prove2.me/submissions/c6b12180-4db6-43d5-afd5-a7e1b765fcd0

import Mathlib
import Definitions.hex_7d.hex_b4.Def_GroundTheory_PAdicHodge_ACrisLog
import Definitions.hex_1c.hex_41.Def_GroundTheory_PAdicHodge_LogPowSeries
import Definitions.hex_0b.hex_63.Def_GroundTheory_PAdicHodge_ACrisPhi
import Theorems.hex_88.hex_e5.Thm_GroundTheory_PAdicHodge_ACris_sum_p_mul_logTermZero_sub_mem
import Theorems.hex_1b.hex_c3.Thm_GroundTheory_PAdicHodge_ACris_isAdicSum_log
import Theorems.hex_07.hex_b9.Thm_GroundTheory_PAdicHodge_ACris_log_eq_of_isAdicSum
import Theorems.hex_e6.hex_06.Thm_GroundTheory_PAdicHodge_IsAdicSum_mul_left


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
open _root_.WittVector Polynomial
open GroundTheory.PAdicHodge.ACris
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p]
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "θ" => fontaineTheta (normInteger K) p
local notation "𝔸" => Localization.Away (p : AInf K p)
local notation "φ" => WittVector.frobeniusEquiv p (PreTilt (normInteger K) p)
local notation "𝔭" => Ideal.span {(p : ACris K p)}
local notation "𝔭₀" => Ideal.span {(p : ACrisZero K p)}
variable {x : AInf K p}
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution (hx : x ∈ RingHom.ker θ) :
    log (one_add_pow_sub_one_mem hx) =
      algebraMap (ACrisZero K p) (ACris K p) (p : ACrisZero K p) * log hx := by
  have hs := (isAdicSum_log hx).mul_left (algebraMap (ACrisZero K p) (ACris K p) (p : ACrisZero K p))
  apply log_eq_of_isAdicSum
  intro k
  obtain ⟨N, hN⟩ := hs k
  refine ⟨max N (p * (p * k + 1)), fun M hM => ?_⟩
  have h1 := hN M (le_of_max_le_left hM)
  have h2 : ∑ n ∈ Finset.range M, algebraMap (ACrisZero K p) (ACris K p) (p : ACrisZero K p) *
      logTerm hx n - ∑ n ∈ Finset.range M, logTerm (one_add_pow_sub_one_mem hx) n ∈ 𝔭 ^ k := by
    have h := algebraMap_mem_pow (sum_p_mul_logTermZero_sub_mem hx (le_of_max_le_right hM))
    rw [map_sub, map_sum, map_sum] at h
    simpa only [map_mul, logTerm] using h
  have := add_mem h1 h2
  simp only at this
  rwa [sub_add_sub_cancel] at this
end GroundTheory.PAdicHodge.ACris
