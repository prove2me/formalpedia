-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WittTilt.false_of_dominant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:49:38.730538+00:00
-- url     : https://prove2.me/submissions/23ee5cfe-7e24-4035-ac38-bf010546376a

import Mathlib
import Definitions.hex_09.hex_92.Def_GroundTheory_PAdicHodge_BCrisNewtonApprox
import Definitions.hex_62.hex_0f.Def_GroundTheory_PAdicHodge_BCrisNewtonDom
import Theorems.hex_dc.hex_d4.Thm_GroundTheory_PAdicHodge_WittTilt_gn_sum_lt
import Theorems.hex_ea.hex_0e.Thm_GroundTheory_PAdicHodge_WittTilt_sum_sub_sum_mem
import Theorems.hex_61.hex_54.Thm_GroundTheory_PAdicHodge_WittTilt_algebraMap_acrisZero_algebraMap
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_e9.hex_77.Thm_GroundTheory_PAdicHodge_WittTilt_exists_approx
import Theorems.hex_8b.hex_e2.Thm_GroundTheory_PAdicHodge_WittTilt_gn_eq_of_gn_sub_lt
import Theorems.hex_a8.hex_75.Thm_GroundTheory_PAdicHodge_WittTilt_gn_mul
import Theorems.hex_82.hex_29.Thm_GroundTheory_PAdicHodge_WittTilt_gn_neg
import Theorems.hex_f6.hex_85.Thm_GroundTheory_PAdicHodge_WittTilt_gn_pow
import Theorems.hex_6a.hex_16.Thm_GroundTheory_PAdicHodge_WittTilt_gn_sub_le_of_mem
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
local notation "𝔸" => Localization.Away (p : AInf K p)
variable {ρ : ℝ}
set_option maxHeartbeats 4000000
namespace GroundTheory.PAdicHodge.WittTilt
private theorem _root_.p2mImportedProof (hp0 : ‖(p : K)‖ ≤ ρ) (hρ1 : ρ < 1) {a b : ACris K p} {Na Nb : ℕ}
    {Fa Fb : ℝ}
    (hsa : ∀ N ≥ Na, ∀ c : ACrisZero K p,
      a - algebraMap _ (ACris K p) c ∈ Ideal.span {(p : ACris K p) ^ N} → gn K p ρ (c : 𝔸) = Fa)
    (hsb : ∀ N ≥ Nb, ∀ c : ACrisZero K p,
      b - algebraMap _ (ACris K p) c ∈ Ideal.span {(p : ACris K p) ^ N} → gn K p ρ (c : 𝔸) = Fb)
    (d : ℕ) (x : ℕ → AInf K p)
    (hsum : ∑ i ∈ Finset.range (d + 1),
      algebraMap (AInf K p) (ACris K p) (x i) * a ^ i * b ^ (d - i) = 0)
    {j : ℕ} (hj : j ∈ Finset.range (d + 1))
    (hpos : 0 < gn K p ρ (algebraMap (AInf K p) 𝔸 (x j)) * Fa ^ j * Fb ^ (d - j))
    (hdom : ∀ i ∈ Finset.range (d + 1), i ≠ j →
      gn K p ρ (algebraMap (AInf K p) 𝔸 (x i)) * Fa ^ i * Fb ^ (d - i) <
        gn K p ρ (algebraMap (AInf K p) 𝔸 (x j)) * Fa ^ j * Fb ^ (d - j)) : False := by
  have hρ0 : 0 < ρ := norm_p_pos.trans_le hp0
  set g := fun i => gn K p ρ (algebraMap (AInf K p) 𝔸 (x i)) * Fa ^ i * Fb ^ (d - i) with hg
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos hρ1
  set N := max n (max Na Nb)
  have hN : ρ ^ N < g j := (pow_le_pow_of_le_one hρ0.le hρ1.le (le_max_left _ _)).trans_lt hn
  obtain ⟨ca, hca⟩ := exists_approx a N
  obtain ⟨cb, hcb⟩ := exists_approx b N
  have hFa := hsa N ((le_max_left _ _).trans (le_max_right _ _)) ca hca
  have hFb := hsb N ((le_max_right _ _).trans (le_max_right _ _)) cb hcb
  set T : ℕ → ACrisZero K p := fun i => algebraMap (AInf K p) (ACrisZero K p) (x i) * ca ^ i * cb ^ (d - i)
  set S : ACrisZero K p := ∑ i ∈ Finset.range (d + 1), T i

  have hS : algebraMap _ (ACris K p) (0 : ACrisZero K p) - algebraMap _ (ACris K p) S ∈
      Ideal.span {(p : ACris K p) ^ N} := by
    have eS : algebraMap (ACrisZero K p) (ACris K p) S = ∑ i ∈ Finset.range (d + 1),
        algebraMap (AInf K p) (ACris K p) (x i) * algebraMap (ACrisZero K p) (ACris K p) ca ^ i *
          algebraMap (ACrisZero K p) (ACris K p) cb ^ (d - i) := by
      simp only [S, T, map_sum, map_mul, map_pow, algebraMap_acrisZero_algebraMap]
    have key := sum_sub_sum_mem (Ideal.span {(p : ACris K p) ^ N}) d
      (fun i => algebraMap (AInf K p) (ACris K p) (x i)) hca hcb
    rw [hsum, zero_sub, ← eS] at key
    rw [map_zero, zero_sub]
    exact key
  have hle := gn_sub_le_of_mem hp0 hρ1 hS
  rw [ZeroMemClass.coe_zero, zero_sub, gn_neg hρ0 hρ1] at hle

  have hT : ∀ i, gn K p ρ ((T i : ACrisZero K p) : 𝔸) = g i := by
    intro i
    simp only [T, MulMemClass.coe_mul, SubmonoidClass.coe_pow]
    rw [gn_mul hρ0 hρ1, gn_mul hρ0 hρ1, gn_pow hρ0 hρ1, gn_pow hρ0 hρ1, hFa, hFb]
    rfl
  have hSsum : ((S : ACrisZero K p) : 𝔸) = ∑ i ∈ Finset.range (d + 1), ((T i : ACrisZero K p) : 𝔸) := by
    simp only [S]
    push_cast
    rfl
  have hrest : gn K p ρ (∑ i ∈ (Finset.range (d + 1)).erase j, ((T i : ACrisZero K p) : 𝔸)) < g j :=
    gn_sum_lt hρ0 hρ1 _ _ hpos fun i hi => by
      rw [hT]
      exact hdom i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
  have hsplit : ((S : ACrisZero K p) : 𝔸) = ((T j : ACrisZero K p) : 𝔸) +
      ∑ i ∈ (Finset.range (d + 1)).erase j, ((T i : ACrisZero K p) : 𝔸) := by
    rw [hSsum, Finset.add_sum_erase _ (fun i => ((T i : ACrisZero K p) : 𝔸)) hj]
  have hSj : gn K p ρ ((S : ACrisZero K p) : 𝔸) = g j := by
    rw [← hT j]
    refine gn_eq_of_gn_sub_lt hρ0 hρ1 ?_
    rw [hsplit, sub_add_cancel_left, gn_neg hρ0 hρ1, hT j]
    exact hrest
  linarith
end GroundTheory.PAdicHodge.WittTilt

private abbrev p2mImportedClaim.{p2mUniv0} : Prop := type_of% @p2mImportedProof.{p2mUniv0}
theorem _root_.solution.{p2mUniv0} : p2mImportedClaim.{p2mUniv0} := @p2mImportedProof.{p2mUniv0}
