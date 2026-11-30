-- Prove2me | solution 1 for GroundTheory.Automorphic.ArchWhittaker.exists_wProj_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T19:52:28.532819+00:00
-- url     : https://prove2.me/submissions/25244980-5e30-49da-8d57-64a6cc783ff2

import Mathlib
import Definitions.hex_81.hex_8e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_FiltrationCocycleLiftCriterion
import Definitions.hex_39.hex_eb.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Weights
import Theorems.hex_58.hex_a2.Thm_GroundTheory_Automorphic_ArchWhittaker_continuous_orbit_kMat
import Theorems.hex_4d.hex_c0.Thm_GroundTheory_Automorphic_ArchWhittaker_inner_wProj
import Theorems.hex_c7.hex_ec.Thm_GroundTheory_Automorphic_ArchWhittaker_fourier_neg_coe_eq_chi
import Theorems.hex_eb.hex_af.Thm_GroundTheory_Automorphic_ArchWhittaker_kMat_zero
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_ec.hex_67.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_smoothMap
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_e6.hex_d9.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_lieEquiv_apply
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_22.hex_07.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
import Theorems.hex_44.hex_1d.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
import Theorems.hex_4f.hex_fd.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
import Theorems.hex_59.hex_ff.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.AdL_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.Ad_one
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_Ad
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_bracket
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightDerivEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightTranslateEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_smoothMap
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.derivLie_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.lieEquiv_apply
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_convolutionCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_lineDerivCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_sub
attribute [local simp] GroundTheory.Automorphic.Sobolev.dualEquiv_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a



set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace Complex MeasureTheory intervalIntegral Filter Topology Set
open scoped Matrix.Norms.L2Operator Real InnerProductSpace ContDiff
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (σ : UnitaryRep FiltrationCocycleLiftCriterion H)
namespace GroundTheory.Automorphic.ArchWhittaker
theorem _root_.solution {x : H} (hx : x ≠ 0) : ∃ j : ℤ, wProj σ j x ≠ 0 := by
  by_contra hall
  push Not at hall
  set φ : ℝ → ℂ := fun θ => ⟪x, σ (kMat θ) x⟫_ℂ with hφ
  have hφc : Continuous φ := continuous_const.inner (continuous_orbit_kMat σ x)
  have hab : (0 : ℝ) < 2 * π := by positivity
  have hcoeff : ∀ n : ℤ, fourierCoeffOn hab φ n = 0 := by
    intro n
    rw [fourierCoeffOn_eq_integral]
    have h1 := inner_wProj σ n x x
    rw [hall n, inner_zero_right] at h1
    have h2 : ∫ θ in (0 : ℝ)..(2 * π), chi n (-θ) * ⟪x, σ (kMat θ) x⟫_ℂ = 0 := by
      have hne : ((2 * π : ℝ)⁻¹ : ℂ) ≠ 0 := by
        rw [ne_eq, inv_eq_zero]; exact_mod_cast hab.ne'
      exact (mul_eq_zero.1 h1.symm).resolve_left hne
    simp_rw [fourier_neg_coe_eq_chi, smul_eq_mul]
    rw [show (∫ θ in (0 : ℝ)..(2 * π), chi n (-θ) * φ θ) = 0 from h2, smul_zero]
  have hL2 : MemLp φ 2 (volume.restrict (Ioc 0 (2 * π))) := by
    refine MemLp.of_bound hφc.aestronglyMeasurable (‖x‖ * ‖x‖) (Eventually.of_forall fun θ => ?_)
    calc ‖φ θ‖ ≤ ‖x‖ * ‖σ (kMat θ) x‖ := norm_inner_le_norm _ _
      _ = ‖x‖ * ‖x‖ := by rw [UnitaryRep.norm_map]
  have hsum := hasSum_sq_fourierCoeffOn hab hL2
  have h0 : HasSum (fun i : ℤ => ‖fourierCoeffOn hab φ i‖ ^ 2) (0 : ℝ) := by
    simp only [hcoeff, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact hasSum_zero
  have hzero : (2 * π - 0)⁻¹ • ∫ θ in (0 : ℝ)..(2 * π), ‖φ θ‖ ^ 2 = 0 := hsum.unique h0
  have hint0 : ∫ θ in (0 : ℝ)..(2 * π), ‖φ θ‖ ^ 2 = 0 := by
    rw [smul_eq_mul, sub_zero] at hzero
    exact (mul_eq_zero.1 hzero).resolve_left (inv_ne_zero hab.ne')

  set g : ℝ → ℝ := fun θ => ‖φ θ‖ ^ 2 with hg
  have hgc : Continuous g := (continuous_norm.comp hφc).pow 2
  have hg0 : 0 < g 0 := by
    simp only [hg, hφ, kMat_zero]
    have : ⟪x, σ 1 x⟫_ℂ ≠ 0 := by
      rw [UnitaryRep.map_one, ContinuousLinearMap.one_apply, inner_self_ne_zero]; exact hx
    positivity
  have hpos : 0 < ∫ θ in (0 : ℝ)..(2 * π), g θ := by
    rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun θ => by positivity) (hgc.intervalIntegrable _ _)]
    refine ⟨hab, ?_⟩
    have hopen : IsOpen (Function.support g) := isOpen_ne_fun hgc continuous_const
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen 0 (Function.mem_support.2 hg0.ne')
    set δ := min ε (2 * π) with hδ
    have hδ0 : 0 < δ := lt_min hε hab
    have hsub : Ioo 0 δ ⊆ Function.support g ∩ Ioc 0 (2 * π) := by
      intro θ hθ
      refine ⟨hball ?_, hθ.1, le_trans hθ.2.le (min_le_right _ _)⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hθ.1]
      exact lt_of_lt_of_le hθ.2 (min_le_left _ _)
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Real.volume_Ioo, sub_zero]
    exact ENNReal.ofReal_pos.2 hδ0
  rw [hint0] at hpos
  exact lt_irrefl _ hpos
end GroundTheory.Automorphic.ArchWhittaker
