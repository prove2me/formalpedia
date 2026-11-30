-- Prove2me | solution 1 for GroundTheory.Automorphic.Reduction.exists_finite_smul_mem_of_height_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:40:05.448904+00:00
-- url     : https://prove2.me/submissions/dab04857-b617-47ac-b2a5-5b6de462a9dc

import Mathlib
import Definitions.hex_81.hex_a8.Def_GroundTheory_AutomorphicForms_ReductionHeight
import Definitions.hex_9a.hex_84.Def_GroundTheory_AutomorphicForms_ReductionIdele
import Definitions.hex_8e.hex_4d.Def_GroundTheory_GlobalFields_Adele_Discrete
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_a0.hex_40.Def_GroundTheory_GlobalFields_IdeleGroups_Restricted
import Definitions.hex_5f.hex_29.Def_GroundTheory_GlobalFields_IdeleGroups_UnitBound
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Theorems.hex_87.hex_a1.Thm_GroundTheory_Automorphic_Reduction_exists_pos_le_height
import Theorems.hex_fe.hex_4a.Thm_GroundTheory_Automorphic_Reduction_finite_setOf_ratVec_mem
import Theorems.hex_c1.hex_1b.Thm_GroundTheory_Automorphic_Reduction_exists_idele_norm_eq
import Theorems.hex_9c.hex_cd.Thm_GroundTheory_Automorphic_Reduction_infComp_ne_zero_of_adelicNorm_pos
import Theorems.hex_f9.hex_ed.Thm_GroundTheory_Automorphic_Reduction_finComp_ne_zero_of_adelicNorm_pos
import Theorems.hex_b6.hex_d4.Thm_GroundTheory_Automorphic_Reduction_norm_mul_le_one_of_mul_eq_one
import Theorems.hex_94.hex_6c.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_smul
import Theorems.hex_4c.hex_42.Thm_GroundTheory_Automorphic_Reduction_euclidNorm_le_sqrt_mul
import Theorems.hex_77.hex_ab.Thm_GroundTheory_Automorphic_Reduction_euclidNorm_nonneg
import Theorems.hex_70.hex_5a.Thm_GroundTheory_Automorphic_Reduction_exists_isCompact_mul_mem_of_ideleModule_mem_Icc
import Theorems.hex_4a.hex_ce.Thm_GroundTheory_Automorphic_Reduction_hasFiniteContent_height
import Theorems.hex_f5.hex_79.Thm_GroundTheory_Automorphic_Reduction_norm_le_euclidNorm_pi
import Theorems.hex_72.hex_8a.Thm_GroundTheory_Automorphic_Reduction_ratVec_smul
import Theorems.hex_43.hex_6d.Thm_GroundTheory_Global_IdeleGroup_ideleModule_eq
import Theorems.hex_f8.hex_e1.Thm_GroundTheory_Global_mem_integralFiniteAdeles


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped NumberField.AdeleRing RestrictedProduct
open GroundTheory.Global GroundTheory.Global.IdeleGroup
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.Reduction
theorem _root_.solution {C : Set (AdelicGLn.AdelicGL K n)} (hC : IsCompact C)
    (B : ℝ) : ∃ F : Set (Fin n → K), F.Finite ∧ ∀ g ∈ C, ∀ x : Fin n → K, x ≠ 0 →
      height g x ≤ B → ∃ c : K, c ≠ 0 ∧ c • x ∈ F := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨∅, Set.finite_empty, fun g _ x hx => absurd (Subsingleton.elim x 0) hx⟩
  obtain ⟨ε, hε, hεC⟩ := exists_pos_le_height hC
  set P₀ : ℝ := ∏ w : InfinitePlace K, √(n : ℝ) ^ w.mult with hP₀
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hP₀pos : 0 < P₀ := Finset.prod_pos fun w _ => pow_pos (Real.sqrt_pos.2 hn') _
  obtain ⟨S, hS, hSmem⟩ :=
    exists_isCompact_mul_mem_of_ideleModule_mem_Icc (K := K) (div_pos hε hP₀pos) B
  set U₁ : Set 𝔸[K] := {a : InfiniteAdeleRing K | ∀ w, ‖a w‖ ≤ 1} ×ˢ
    (integralFiniteAdeles (𝓞 K) K : Set (FiniteAdeleRing (𝓞 K) K)) with hU₁def
  have hU₁ : IsCompact U₁ := by
    refine IsCompact.prod ?_ (isCompact_integralFiniteAdeles K)
    have : {a : InfiniteAdeleRing K | ∀ w, ‖a w‖ ≤ 1} =
        Set.pi univ (fun w : InfinitePlace K => Metric.closedBall (0 : w.Completion) 1) := by
      ext a
      exact ⟨fun h w _ => mem_closedBall_zero_iff.2 (h w),
        fun h w => mem_closedBall_zero_iff.1 (h w (mem_univ w))⟩
    rw [this]
    exact isCompact_univ_pi fun w => isCompact_closedBall 0 1
  set U : Set (Fin n → 𝔸[K]) := Set.pi univ fun _ => U₁ with hUdef
  have hU : IsCompact U := isCompact_univ_pi fun _ => hU₁
  set D := (fun p : IdeleGroup K × (Fin n → 𝔸[K]) => ((p.1 : 𝔸[K]) • p.2)) '' (S ×ˢ U) with hDdef
  have hD : IsCompact D := (hS.prod hU).image
    ((Units.continuous_val.comp continuous_fst).smul continuous_snd)
  set D' := (fun p : (Fin n → 𝔸[K]) × AdelicGLn.AdelicGL K n =>
    p.1 ᵥ* ((p.2⁻¹ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K])) '' (D ×ˢ C) with hD'def
  have hD' : IsCompact D' := (hD.prod hC).image (Continuous.matrix_vecMul continuous_fst
    ((Units.continuous_val (M := Matrix (Fin n) (Fin n) 𝔸[K])).comp (continuous_inv.comp continuous_snd)))
  refine ⟨{x | ratVec x ∈ D'}, finite_setOf_ratVec_mem hD', fun g hg x hx hxB => ?_⟩
  set y := ratVec x ᵥ* (g : Matrix (Fin n) (Fin n) 𝔸[K]) with hy
  have hyc : HasFiniteContent y := hasFiniteContent_height g hx
  have hypos : 0 < adelicNorm y := lt_of_lt_of_le hε (hεC g hg x hx)
  obtain ⟨s, hsw, hsv⟩ := exists_idele_norm_eq hyc (infComp_ne_zero_of_adelicNorm_pos hypos)
    (finComp_ne_zero_of_adelicNorm_pos hyc hypos)
  have hmod : (ideleModule K s : ℝ) =
      (∏ w, ‖infComp w y‖ ^ w.mult) * ∏ᶠ v, ‖finComp v y‖ := by
    rw [ideleModule_eq]
    simp_rw [hsw, hsv]
  have hfp : 0 ≤ ∏ᶠ v, ‖finComp v y‖ := finprod_nonneg fun _ => norm_nonneg _
  have hup : (ideleModule K s : ℝ) ≤ B := by
    refine le_trans ?_ hxB
    rw [hmod, height, ← hy, adelicNorm]
    exact mul_le_mul_of_nonneg_right (Finset.prod_le_prod (fun _ _ => pow_nonneg (norm_nonneg _) _)
      fun w _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_euclidNorm_pi _) _) hfp
  have hlow : ε / P₀ ≤ (ideleModule K s : ℝ) := by
    rw [div_le_iff₀ hP₀pos]
    refine (hεC g hg x hx).trans ?_
    rw [hmod, height, ← hy, adelicNorm, mul_comm _ P₀, ← mul_assoc, hP₀, ← Finset.prod_mul_distrib]
    refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod (fun _ _ => pow_nonneg (euclidNorm_nonneg _) _)
      fun w _ => ?_) hfp
    rw [← mul_pow]
    exact pow_le_pow_left₀ (euclidNorm_nonneg _) (euclidNorm_le_sqrt_mul _) _
  obtain ⟨c, hc⟩ := hSmem s hlow hup
  refine ⟨(c : K), c.ne_zero, ?_⟩
  have hsinv : ((s : 𝔸[K]) * ((s⁻¹ : IdeleGroup K) : 𝔸[K])) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hz : ((s⁻¹ : IdeleGroup K) : 𝔸[K]) • y ∈ U := by
    intro i _
    refine ⟨fun w => ?_, ?_⟩
    · show ‖(((s⁻¹ : IdeleGroup K) : 𝔸[K]) * y i).1 w‖ ≤ 1
      rw [adele_fst_mul_apply]
      exact norm_mul_le_one_of_mul_eq_one (infinite_mul_inv s w)
        ((norm_le_pi_norm (infComp w y) i).trans (hsw w).ge)
    · show (((s⁻¹ : IdeleGroup K) : 𝔸[K]) * y i).2 ∈ integralFiniteAdeles (𝓞 K) K
      rw [mem_integralFiniteAdeles]
      intro v
      rw [adele_snd_mul_apply]
      exact mem_of_norm_le_one v (norm_mul_le_one_of_mul_eq_one (finite_mul_inv s v)
        ((norm_le_pi_norm (finComp v y) i).trans (hsv v).ge))
  refine ⟨(algebraMap K 𝔸[K] (c : K) • y, g), ⟨⟨(diagonal K c * s, ((s⁻¹ : IdeleGroup K) : 𝔸[K]) • y),
    ⟨hc, hz⟩, ?_⟩, hg⟩, ?_⟩
  · show ((diagonal K c * s : IdeleGroup K) : 𝔸[K]) • (((s⁻¹ : IdeleGroup K) : 𝔸[K]) • y) =
      algebraMap K 𝔸[K] (c : K) • y
    rw [smul_smul, Units.val_mul, mul_assoc, hsinv, mul_one, coe_diagonal]
  · show (algebraMap K 𝔸[K] (c : K) • y) ᵥ* ((g⁻¹ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) =
      ratVec ((c : K) • x)
    rw [smul_vecMul, hy, vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, vecMul_one,
      ratVec_smul]
end GroundTheory.Automorphic.Reduction
