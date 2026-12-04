-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.iotaQ_logJ_mul_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:52:02.555488+00:00
-- url     : https://prove2.me/submissions/244f13fa-184a-478e-8e2c-7b1dc8f4e748

import Mathlib
import Definitions.hex_79.hex_3a.Def_GroundTheory_PAdicHodge_WAKummerEps
import Definitions.hex_4a.hex_6d.Def_GroundTheory_PAdicHodge_FundamentalSeqLog
import Definitions.hex_bb.hex_4b.Def_GroundTheory_PAdicHodge_FundamentalSeqBCris
import Definitions.hex_2d.hex_ee.Def_GroundTheory_PAdicHodge_ACrisFrobFixed
import Definitions.hex_2d.hex_07.Def_GroundTheory_PAdicHodge_WAKummerLog
import Theorems.hex_70.hex_dc.Thm_GroundTheory_PAdicHodge_ACris_mk_sum_logTermJ_mul_sub
import Theorems.hex_5f.hex_66.Thm_GroundTheory_PAdicHodge_ACris_coe_dpowJ
import Theorems.hex_eb.hex_3d.Thm_GroundTheory_PAdicHodge_ACris_coe_iotaZero
import Theorems.hex_5c.hex_2e.Thm_GroundTheory_PAdicHodge_ACris_iotaM_of
import Theorems.hex_52.hex_69.Thm_GroundTheory_PAdicHodge_ACris_isAdicSum_logJ
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_PAdicHodge_IsAdicSum_congr
import Theorems.hex_d3.hex_3d.Thm_GroundTheory_PAdicHodge_IsAdicSum_sub
import Theorems.hex_53.hex_f3.Thm_GroundTheory_PAdicHodge_IsAdicSum_unique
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
set_option maxHeartbeats 2000000
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {x k : AInf K p} (hx : x ∈ pdIdeal K p) (hk : k ∈ RingHom.ker θ)
    (hz : x + (1 + x) * k ∈ pdIdeal K p) :
    iotaQ K p 2 (logJ hz) - iotaQ K p 2 (logJ hx) =
      Ideal.Quotient.mk (kerAway K p ^ 2) (algebraMap (AInf K p) 𝔸 k) := by
  have hle : 𝔭 ≤ (Ideal.span {(p : acrisQ K p 2)}).comap (embedding₂ K p 2) := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_natCast]
    exact Ideal.mem_span_singleton_self _
  have hterm : ∀ {w : AInf K p} (hw : w ∈ pdIdeal K p) (n : ℕ),
      ((embedding₂ K p 2 (logTermJA hw n) : acrisQ K p 2) : 𝔸 ⧸ kerAway K p ^ 2) =
        Ideal.Quotient.mk (kerAway K p ^ 2) (logTermJ hw n : 𝔸) := fun hw n => by
    rw [logTermJA, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      iotaM_of, coe_iotaZero]
  have hs := ((isAdicSum_logJ hz).map (embedding₂ K p 2) hle).sub ((isAdicSum_logJ hx).map (embedding₂ K p 2) hle)
  have hkA : algebraMap (AInf K p) 𝔸 k ∈ ACrisZero K p := Subalgebra.algebraMap_mem _ k
  set tk : acrisQ K p 2 := ⟨Ideal.Quotient.mk _ (algebraMap (AInf K p) 𝔸 k), mk_mem_acrisQ 2 hkA⟩ with htk
  have hs' : IsAdicSum (Ideal.span {(p : acrisQ K p 2)})
      (fun n => embedding₂ K p 2 (logTermJA hz n) - embedding₂ K p 2 (logTermJA hx n)) tk := by
    intro j
    refine ⟨p * j, fun M hM => ?_⟩
    set w : ACrisZero K p := algebraMap (AInf K p) (ACrisZero K p) k * (-1) ^ M *
      (M.factorial : ACrisZero K p) * dpowJ hx M with hw
    have hwmem : w ∈ Ideal.span {(p : ACrisZero K p)} ^ j :=
      Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (natCast_mem_pow (pow_dvd_factorial hM)))
    have hmem : iotaZero K p 2 w ∈ Ideal.span {(p : acrisQ K p 2)} ^ j :=
      (Ideal.le_comap_pow _ j) (Ideal.pow_right_mono (span_p_le_comap_iotaZero 2) j hwmem)
    convert hmem using 1
    apply Subtype.ext
    rw [AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finsetSum]
    simp only [AddSubgroupClass.coe_sub, hterm]
    rw [mk_sum_logTermJ_mul_sub hx hk hz M, coe_iotaZero, htk, ← map_sub]
    congr 1
    rw [hw, Subalgebra.coe_mul, Subalgebra.coe_mul, Subalgebra.coe_mul, coe_dpowJ]
    simp only [Subalgebra.coe_algebraMap, Subalgebra.coe_pow, Subalgebra.coe_neg,
      Subalgebra.coe_one, SubringClass.coe_natCast]
    rw [map_sub, map_mul, map_pow, map_neg, neg_pow (algebraMap (AInf K p) 𝔸 x), ← factorial_mul_dpow]
    ring
  have h := hs.unique hs'
  rw [iotaQ, RingHom.comp_apply, RingHom.comp_apply, ← map_sub, h]
  rfl
end GroundTheory.PAdicHodge.ACris
