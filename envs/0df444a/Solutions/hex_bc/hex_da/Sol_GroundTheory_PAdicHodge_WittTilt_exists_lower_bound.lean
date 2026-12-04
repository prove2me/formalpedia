-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WittTilt.exists_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:15:29.643771+00:00
-- url     : https://prove2.me/submissions/f4d4dd4b-f77e-4154-b15f-66124a076e1a

import Mathlib
import Definitions.hex_07.hex_fe.Def_GroundTheory_PAdicHodge_BCrisNewtonNorm
import Definitions.hex_cc.hex_01.Def_GroundTheory_PAdicHodge_ACrisBdRInj
import Definitions.hex_09.hex_92.Def_GroundTheory_PAdicHodge_BCrisNewtonApprox
import Theorems.hex_b0.hex_0a.Thm_GroundTheory_PAdicHodge_WittTilt_gn_p_pow_mul
import Theorems.hex_16.hex_c0.Thm_GroundTheory_PAdicHodge_WittTilt_le_gn_of_ker_eq_span
import Theorems.hex_6a.hex_af.Thm_GroundTheory_PAdicHodge_WittTilt_exists_iotaQ_ne_zero
import Theorems.hex_d8.hex_8d.Thm_GroundTheory_PAdicHodge_ACris_iotaQ_of
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_59.hex_fc.Thm_GroundTheory_PAdicHodge_WittTilt_exists_eq_pow_mul_add_xi_pow_mul
import Theorems.hex_68.hex_12.Thm_GroundTheory_PAdicHodge_WittTilt_norm_p_lt_one
import Theorems.hex_6a.hex_1d.Thm_GroundTheory_PAdicHodge_WittTilt_norm_p_pos
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
import Theorems.hex_b4.hex_89.Thm_P2M_GroundTheory_PAdicHodge_WittTilt_teichLift___5f5b1ec71a65
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
attribute [local simp] P2M_GroundTheory_PAdicHodge_WittTilt_teichLift___5f5b1ec71a65



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WittTilt
open _root_.WittVector Laurent ACris
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p] [CharZero K]
local notation "𝒪" => normInteger K
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "𝔸" => Localization.Away (p : AInf K p)
local notation "θ" => fontaineTheta (normInteger K) p
variable {ρ : ℝ}
set_option maxHeartbeats 1600000
namespace GroundTheory.PAdicHodge.WittTilt
theorem _root_.solution {a : ACris K p} (ha : a ≠ 0) :
    ∃ (B : ℝ) (N₀ : ℕ), 0 < B ∧ ∀ N ≥ N₀, ∀ c : ACrisZero K p,
      a - algebraMap _ (ACris K p) c ∈ Ideal.span {(p : ACris K p) ^ N} →
        B < gn K p ‖(p : K)‖ (c : 𝔸) := by
  set r₀ := ‖(p : K)‖ with hr₀
  have hr0 : 0 < r₀ := norm_p_pos
  have hr1 : r₀ < 1 := norm_p_lt_one
  obtain ⟨m, hm⟩ := exists_iotaQ_ne_zero ha
  set Q := 𝔸 ⧸ kerAway K p ^ (m + 1)
  set v := (m + 1 - 1).factorial.factorization p with hv
  have hx : (p : Q) ^ v * iotaQ K p (m + 1) a ∈ latticeQ K p (m + 1) :=
    pow_mul_mem_latticeQ (m + 1) _ (embedding₂ K p (m + 1) a).2
  set x : latticeQ K p (m + 1) := ⟨_, hx⟩ with hx_def
  have hx0 : x ≠ 0 := by
    intro h0
    apply hm
    have h1 : (p : Q) ^ v * iotaQ K p (m + 1) a = 0 := congrArg Subtype.val h0
    exact ((isUnit_p_quot (K := K) (p := p) (m + 1)).pow v).mul_right_eq_zero.1 h1
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, ¬ ∃ w : latticeQ K p (m + 1),
      x = (p : latticeQ K p (m + 1)) ^ k₀ * w := by
    by_contra h
    push_neg at h
    apply hx0
    refine IsHausdorff.haus' (I := Ideal.span {(p : latticeQ K p (m + 1))}) x fun n => ?_
    obtain ⟨w, hw⟩ := h n
    rw [SModEq.zero, Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact ⟨w, hw⟩
  refine ⟨r₀ ^ (k₀ + v + m), k₀, pow_pos hr0 _, fun N hN c hc => ?_⟩
  by_contra hle
  push_neg at hle
  obtain ⟨M, c', hc'⟩ := IsLocalization.Away.surj (p : AInf K p) (c : 𝔸)
  rw [map_natCast] at hc'
  have hgc' : gn K p r₀ (algebraMap _ 𝔸 c') ≤ r₀ ^ ((k₀ + v + M) + m) := by
    rw [← hc', mul_comm, gn_p_pow_mul hr0 hr1]
    calc r₀ ^ M * gn K p r₀ (c : 𝔸) ≤ r₀ ^ M * r₀ ^ (k₀ + v + m) :=
          mul_le_mul_of_nonneg_left hle (pow_nonneg hr0.le M)
      _ = r₀ ^ ((k₀ + v + M) + m) := by rw [← pow_add]; congr 1; ring
  obtain ⟨w, z, hwz⟩ := exists_eq_pow_mul_add_xi_pow_mul ker_eq_span_xiGen
    (le_gn_of_ker_eq_span ker_eq_span_xiGen) m (k₀ + v + M) c' hgc'
  have hmk : Ideal.Quotient.mk (kerAway K p ^ (m + 1)) (c : 𝔸) =
      (p : Q) ^ (k₀ + v) * Ideal.Quotient.mk (kerAway K p ^ (m + 1)) (algebraMap _ 𝔸 w) := by
    have hz0 : Ideal.Quotient.mk (kerAway K p ^ (m + 1))
        (algebraMap (AInf K p) 𝔸 (xiGen K p ^ (m + 1) * z)) = 0 := by
      rw [mk_eq_zero_iff, map_mul]; exact dvd_mul_right _ _
    have e1 : Ideal.Quotient.mk (kerAway K p ^ (m + 1)) (c : 𝔸) * (p : Q) ^ M =
        (p : Q) ^ M * ((p : Q) ^ (k₀ + v) * Ideal.Quotient.mk (kerAway K p ^ (m + 1)) (algebraMap _ 𝔸 w)) := by
      have := congrArg (Ideal.Quotient.mk (kerAway K p ^ (m + 1))) hc'
      rw [map_mul, map_pow, map_natCast] at this
      rw [this, hwz, map_add, map_add, hz0, add_zero]
      simp only [map_mul, map_pow, map_natCast]
      ring
    rw [mul_comm] at e1
    exact ((isUnit_p_quot (K := K) (p := p) (m + 1)).pow M).mul_left_cancel e1
  obtain ⟨α, hα⟩ := Ideal.mem_span_singleton'.1 hc
  have hiota : iotaQ K p (m + 1) a = Ideal.Quotient.mk (kerAway K p ^ (m + 1)) (c : 𝔸) +
      (p : Q) ^ N * iotaQ K p (m + 1) α := by
    have := congrArg (iotaQ K p (m + 1)) hα
    rw [map_mul, map_pow, map_natCast, map_sub,
      show algebraMap (ACrisZero K p) (ACris K p) c = _root_.AdicCompletion.of _ _ c from rfl,
      iotaQ_of] at this
    linear_combination -this
  apply hk₀
  have hαL : (p : Q) ^ v * iotaQ K p (m + 1) α ∈ latticeQ K p (m + 1) :=
    pow_mul_mem_latticeQ (m + 1) _ (embedding₂ K p (m + 1) α).2
  have hwL : Ideal.Quotient.mk (kerAway K p ^ (m + 1)) (algebraMap _ 𝔸 w) ∈ latticeQ K p (m + 1) :=
    ⟨w, rfl⟩
  have hpL : (p : Q) ∈ latticeQ K p (m + 1) := natCast_mem _ p
  refine ⟨⟨(p : Q) ^ (2 * v) * Ideal.Quotient.mk (kerAway K p ^ (m + 1)) (algebraMap _ 𝔸 w) +
    (p : Q) ^ (N - k₀) * ((p : Q) ^ v * iotaQ K p (m + 1) α),
    add_mem (mul_mem (pow_mem hpL _) hwL) (mul_mem (pow_mem hpL _) hαL)⟩, ?_⟩
  apply Subtype.ext
  simp only [hx_def, MulMemClass.coe_mul, SubmonoidClass.coe_pow, SubringClass.coe_natCast]
  have hpN : (p : Q) ^ N = (p : Q) ^ k₀ * (p : Q) ^ (N - k₀) := by
    rw [← pow_add]; congr 1; omega
  rw [hiota, hmk, hpN]
  ring
end GroundTheory.PAdicHodge.WittTilt
