-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.tendsto_theta_logJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T15:52:34.986756+00:00
-- url     : https://prove2.me/submissions/cac9ed16-2d5c-4de9-bd4a-e55b7618c776

import Mathlib
import Definitions.hex_79.hex_3a.Def_GroundTheory_PAdicHodge_WAKummerEps
import Definitions.hex_4a.hex_6d.Def_GroundTheory_PAdicHodge_FundamentalSeqLog
import Definitions.hex_bb.hex_4b.Def_GroundTheory_PAdicHodge_FundamentalSeqBCris
import Definitions.hex_2d.hex_ee.Def_GroundTheory_PAdicHodge_ACrisFrobFixed
import Definitions.hex_2d.hex_07.Def_GroundTheory_PAdicHodge_WAKummerLog
import Theorems.hex_0d.hex_fc.Thm_GroundTheory_PAdicHodge_ACris_span_p_le_comap_theta
import Theorems.hex_0f.hex_f9.Thm_GroundTheory_PAdicHodge_ACris_coe_theta_logTermJA
import Theorems.hex_52.hex_69.Thm_GroundTheory_PAdicHodge_ACris_isAdicSum_logJ
import Theorems.hex_fe.hex_e8.Thm_GroundTheory_PAdicHodge_IsRegular_coe_basisOfIsAdmissible
import Theorems.hex_b9.hex_be.Thm_GroundTheory_PAdicHodge_coe_toInvariantRing
import Theorems.hex_42.hex_12.Thm_GroundTheory_PAdicHodge_normTrace_zero
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_3a.hex_ed.Thm_P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
import Theorems.hex_ad.hex_46.Thm_P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.IsRegular.coe_basisOfIsAdmissible
attribute [local simp] GroundTheory.PAdicHodge.coe_toInvariantRing
attribute [local simp] GroundTheory.PAdicHodge.normTrace_zero
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open _root_.WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p]
local notation "𝒪" => normInteger K
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "θ" => fontaineTheta (normInteger K) p
local notation "𝔸" => Localization.Away (p : AInf K p)
local notation "𝔭" => Ideal.span {(p : ACris K p)}
variable [CharZero K]
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {x : AInf K p} (hx : x ∈ pdIdeal K p) :
    Filter.Tendsto (fun N => ∑ n ∈ Finset.range N,
        (-1) ^ n * ((θ x : 𝒪) : K) ^ (n + 1) / ((n + 1 : ℕ) : K))
      Filter.atTop (nhds ((theta K p (logJ hx) : 𝒪) : K)) := by
  have hs := (isAdicSum_logJ hx).map (theta K p) span_p_le_comap_theta
  rw [Metric.tendsto_atTop]
  intro r hr
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hr (IsPerfectoidField.norm_natCast_lt_one (K := K) (p := p))
  obtain ⟨N, hN⟩ := hs k
  refine ⟨N, fun M hM => ?_⟩
  have h1 := hN M hM
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at h1
  obtain ⟨c, hc⟩ := h1
  have e : ∑ n ∈ Finset.range M, (-1) ^ n * ((θ x : 𝒪) : K) ^ (n + 1) / ((n + 1 : ℕ) : K) =
      ((∑ n ∈ Finset.range M, theta K p (logTermJA hx n) : 𝒪) : K) := by
    rw [AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_congr rfl fun n _ => (coe_theta_logTermJA hx n).symm
  rw [dist_eq_norm, e, ← norm_neg, neg_sub, ← AddSubgroupClass.coe_sub, ← hc, MulMemClass.coe_mul,
    norm_mul, SubmonoidClass.coe_pow, norm_pow]
  calc ‖(c : K)‖ * ‖((p : 𝒪) : K)‖ ^ k ≤ 1 * ‖(p : K)‖ ^ k := by
        gcongr
        · exact mem_normInteger.1 c.2
        · exact le_of_eq (by simp)
    _ < r := by rw [one_mul]; exact hk
end GroundTheory.PAdicHodge.ACris
