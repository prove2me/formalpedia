-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.exists_summable_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:26:47.994611+00:00
-- url     : https://prove2.me/submissions/6bdf68cc-9f0f-4ca7-be0a-a6124cd06aa0

import Mathlib
import Definitions.hex_5a.hex_3a.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLatticeBounds
import Definitions.hex_4f.hex_a5.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLatticeCont
import Theorems.hex_3c.hex_4d.Thm_GroundTheory_Automorphic_GJGlobal_continuous_infNorm_coe_inv
import Theorems.hex_8c.hex_f2.Thm_GroundTheory_Automorphic_GJGlobal_centralScale_mono
import Theorems.hex_05.hex_f8.Thm_GroundTheory_Automorphic_GJGlobal_centralScale_pos
import Theorems.hex_d7.hex_6a.Thm_GroundTheory_Automorphic_GJGlobal_continuous_finMat_coe
import Theorems.hex_6c.hex_46.Thm_GroundTheory_Automorphic_GJGlobal_exists_ideal_mul_mul
import Theorems.hex_d3.hex_9c.Thm_GroundTheory_Automorphic_GJGlobal_exists_majorant
import Theorems.hex_da.hex_08.Thm_GroundTheory_Automorphic_GJGlobal_infNorm_nonneg
import Theorems.hex_d4.hex_b8.Thm_GroundTheory_Automorphic_GJGlobal_latticeWeight_nonneg
import Theorems.hex_cb.hex_14.Thm_GroundTheory_Automorphic_GJGlobal_norm_le_twistedWeight
import Theorems.hex_7c.hex_1c.Thm_GroundTheory_Automorphic_GJGlobal_summable_latticeWeight
import Theorems.hex_85.hex_01.Thm_GroundTheory_Automorphic_GJGlobal_twistedWeight_le
import Theorems.hex_e0.hex_6e.Thm_GroundTheory_Automorphic_GJGlobal_twistedWeight_nonneg
import Theorems.hex_b8.hex_77.Thm_GroundTheory_Automorphic_IsStrictUpper_mul_left
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Topology Filter Set
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open GroundTheory.Global GJMatrix
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.GJGlobal
theorem _root_.solution {Φ : Matrix (Fin n) (Fin n) 𝔸[K] → ℂ}
    (hΦ : Φ ∈ matrixSchwartzBruhat K n) (t₁ : {r : ℝ // 0 < r})
    {A B : Set (AdelicGLn.AdelicGL K n)} (hA : IsCompact A) (hB : IsCompact B) :
    ∃ u : Matrix (Fin n) (Fin n) K → ℝ, Summable u ∧ ∀ t : {r : ℝ // 0 < r}, (t₁ : ℝ) ≤ t →
      ∀ a ∈ A, ∀ b ∈ B, ∀ ξ, ‖Φ (((Reduction.centralSection K n t * a : AdelicGLn.AdelicGL K n) :
        Matrix (Fin n) (Fin n) 𝔸[K]) * ratMat ξ * (b : Matrix (Fin n) (Fin n) 𝔸[K]))‖ ≤ u ξ := by
  set M : ℕ := Module.finrank ℝ (Fin n × Fin n → mixedEmbedding.mixedSpace K) + 1 with hM
  obtain ⟨C₁, hC₁, I, hmaj⟩ := exists_majorant hΦ M
  set Q : Set (Matrix (Fin n) (Fin n) 𝔸ᶠ[K]) := (fun g : AdelicGLn.AdelicGL K n =>
    finMat ((g⁻¹ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K])) '' (A ∪ B) with hQ
  have hQc : IsCompact Q := (hA.union hB).image (continuous_finMat_coe.comp continuous_inv)
  obtain ⟨J, hJ⟩ := exists_ideal_mul_mul hQc I
  obtain ⟨R, hR⟩ := (hA.union hB).exists_bound_of_continuousOn
    (continuous_infNorm_coe_inv (K := K) (n := n)).continuousOn
  set m : ℝ := (max 1 (centralScale (K := K) n t₁)⁻¹) ^ M with hm
  have hm0 : 0 ≤ m := pow_nonneg (zero_le_one.trans (le_max_left _ _)) M
  set R' : ℝ := 1 + max R 0 with hR'
  refine ⟨fun ξ => C₁ * m * (R' * R') ^ M * latticeWeight J M ξ,
    (summable_latticeWeight J (by omega)).mul_left _, fun t ht a ha b hb ξ => ?_⟩
  have hpt := norm_le_twistedWeight hC₁ hmaj t a⁻¹ b ξ
  rw [inv_inv] at hpt
  have hxQ : finMat ((a⁻¹ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) ∈ Q :=
    ⟨a, Or.inl ha, rfl⟩
  have hyQ : finMat ((b⁻¹ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) ∈ Q :=
    ⟨b, Or.inr hb, rfl⟩
  have htw := twistedWeight_le hJ M hxQ hyQ ξ
  have hRa : infNorm ((a⁻¹ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) ≤ max R 0 := by
    have := hR a (Or.inl ha)
    rw [Real.norm_of_nonneg (infNorm_nonneg _)] at this
    exact this.trans (le_max_left _ _)
  have hRb : infNorm ((b⁻¹ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) ≤ max R 0 := by
    have := hR b (Or.inr hb)
    rw [Real.norm_of_nonneg (infNorm_nonneg _)] at this
    exact this.trans (le_max_left _ _)
  have hmt : (max 1 (centralScale (K := K) n t)⁻¹) ^ M ≤ m := by
    refine pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) (max_le_max le_rfl ?_) M
    exact inv_anti₀ (centralScale_pos n t₁) (centralScale_mono ht)
  have hlw := latticeWeight_nonneg J M ξ
  have hcomb : ((1 + infNorm ((a⁻¹ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K])) *
      (1 + infNorm ((b⁻¹ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]))) ^ M ≤
      (R' * R') ^ M := by
    refine pow_le_pow_left₀ (mul_nonneg (by linarith [infNorm_nonneg ((a⁻¹ :
      AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K])]) (by linarith [infNorm_nonneg ((b⁻¹ :
        AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K])])) ?_ M
    exact mul_le_mul (by linarith) (by linarith)
      (by linarith [infNorm_nonneg ((b⁻¹ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K])])
      (by linarith [le_max_right R 0])
  calc ‖Φ (((Reduction.centralSection K n t * a : AdelicGLn.AdelicGL K n) :
        Matrix (Fin n) (Fin n) 𝔸[K]) * ratMat ξ * (b : Matrix (Fin n) (Fin n) 𝔸[K]))‖
      ≤ C₁ * (max 1 (centralScale (K := K) n t)⁻¹) ^ M * twistedWeight I M a⁻¹ b ξ := hpt
    _ ≤ C₁ * m * ((R' * R') ^ M * latticeWeight J M ξ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hmt hC₁)
          (htw.trans (mul_le_mul_of_nonneg_right hcomb hlw))
          (twistedWeight_nonneg I M a⁻¹ b ξ) (mul_nonneg hC₁ hm0)
    _ = C₁ * m * (R' * R') ^ M * latticeWeight J M ξ := by ring
end GroundTheory.Automorphic.GJGlobal
