-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WittTilt.exists_eq_pow_mul_add_xi_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:37:47.145071+00:00
-- url     : https://prove2.me/submissions/6cd5dd30-4b94-44bd-b1c1-b999109929d6

import Mathlib
import Definitions.hex_ff.hex_5f.Def_GroundTheory_PAdicHodge_BCrisNewtonLift
import Definitions.hex_9f.hex_e1.Def_GroundTheory_PAdicHodge_FactorizationFactorialLe
import Definitions.hex_e0.hex_36.Def_GroundTheory_PAdicHodge_KerTheta
import Definitions.hex_07.hex_fe.Def_GroundTheory_PAdicHodge_BCrisNewtonNorm
import Theorems.hex_ad.hex_24.Thm_GroundTheory_PAdicHodge_WittTilt_gn_nonneg
import Theorems.hex_a8.hex_75.Thm_GroundTheory_PAdicHodge_WittTilt_gn_mul
import Theorems.hex_77.hex_2f.Thm_GroundTheory_PAdicHodge_WittTilt_gn_sub_le
import Theorems.hex_f6.hex_85.Thm_GroundTheory_PAdicHodge_WittTilt_gn_pow
import Theorems.hex_10.hex_3c.Thm_GroundTheory_PAdicHodge_WittTilt_gn_natCast_p
import Theorems.hex_65.hex_d5.Thm_GroundTheory_PAdicHodge_WittTilt_gn_algebraMap_le_one
import Theorems.hex_6a.hex_1d.Thm_GroundTheory_PAdicHodge_WittTilt_norm_p_pos
import Theorems.hex_68.hex_12.Thm_GroundTheory_PAdicHodge_WittTilt_norm_p_lt_one
import Theorems.hex_c1.hex_3f.Thm_GroundTheory_PAdicHodge_WittTilt_exists_eq_pow_mul_add_xi_mul
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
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
open _root_.WittVector Laurent
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p]
local notation "𝒪" => normInteger K
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "K♭" => Tilt K NormedField.valuation (normInteger K) normInteger_integers p
local notation "𝔸" => Localization.Away (p : AInf K p)
local notation "θ" => fontaineTheta (normInteger K) p
variable {ρ : ℝ}
variable [CharZero K]
namespace GroundTheory.PAdicHodge.WittTilt
theorem _root_.solution {ξ : AInf K p} (hξ : RingHom.ker θ = Ideal.span {ξ})
    (hξr : ‖(p : K)‖ ≤ gn K p ‖(p : K)‖ (algebraMap (AInf K p) 𝔸 ξ)) (m : ℕ) :
    ∀ (k : ℕ) (y : AInf K p), gn K p ‖(p : K)‖ (algebraMap (AInf K p) 𝔸 y) ≤ ‖(p : K)‖ ^ (k + m) →
      ∃ w z : AInf K p, y = (p : AInf K p) ^ k * w + ξ ^ (m + 1) * z := by
  set r₀ := ‖(p : K)‖ with hr₀
  have hr0 : 0 < r₀ := norm_p_pos
  have hr1 : r₀ < 1 := norm_p_lt_one
  induction m with
  | zero =>
    intro k y hy
    simpa using exists_eq_pow_mul_add_xi_mul hξ (by simpa using hy)
  | succ m ih =>
    intro k y hy
    obtain ⟨w₀, y₁, h₀⟩ := exists_eq_pow_mul_add_xi_mul hξ (k := k + (m + 1)) hy
    have hb : gn K p r₀ (algebraMap _ 𝔸 (ξ * y₁)) ≤ r₀ ^ (k + (m + 1)) := by
      have e : ξ * y₁ = y - (p : AInf K p) ^ (k + (m + 1)) * w₀ := by rw [h₀]; ring
      rw [e, map_sub, map_mul, map_pow, map_natCast]
      refine (gn_sub_le hr0 hr1 _ _).trans (max_le hy ?_)
      rw [gn_mul hr0 hr1, gn_pow hr0 hr1, gn_natCast_p hr0]
      exact mul_le_of_le_one_right (by positivity) (gn_algebraMap_le_one hr0 hr1.le w₀)
    rw [map_mul, gn_mul hr0 hr1] at hb
    have hy₁ : gn K p r₀ (algebraMap _ 𝔸 y₁) ≤ r₀ ^ (k + m) := by
      have h1 := mul_le_mul_of_nonneg_right hξr (gn_nonneg hr0 (algebraMap _ 𝔸 y₁))
      have h2 : r₀ * gn K p r₀ (algebraMap _ 𝔸 y₁) ≤ r₀ * r₀ ^ (k + m) := by
        calc _ ≤ _ := h1
          _ ≤ r₀ ^ (k + (m + 1)) := hb
          _ = r₀ * r₀ ^ (k + m) := by ring
      exact le_of_mul_le_mul_left h2 hr0
    obtain ⟨w₁, z₁, h₁⟩ := ih k y₁ hy₁
    refine ⟨(p : AInf K p) ^ (m + 1) * w₀ + ξ * w₁, z₁, ?_⟩
    rw [h₀, h₁]
    ring
end GroundTheory.PAdicHodge.WittTilt
