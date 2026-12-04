-- Prove2me | solution 1 for GroundTheory.Automorphic.ArchWhittaker.exists_whitSpace_le_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:07:32.697455+00:00
-- url     : https://prove2.me/submissions/8973fa7c-5bee-4aa8-baf7-706d8f8aa39a

import Mathlib
import Definitions.hex_aa.hex_46.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_HasDerivAtCompLog
import Definitions.hex_ca.hex_38.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Uniqueness
import Theorems.hex_68.hex_89.Thm_GroundTheory_Automorphic_ArchWhittaker_lT_map_eq_zero
import Theorems.hex_9d.hex_70.Thm_GroundTheory_Automorphic_ArchWhittaker_exists_weight_data
import Theorems.hex_60.hex_45.Thm_GroundTheory_Automorphic_ArchWhittaker_toLin_sub_smul
import Theorems.hex_cc.hex_b1.Thm_GroundTheory_Automorphic_ArchWhittaker_isSmoothContinuous_toLin
import Theorems.hex_91.hex_d4.Thm_GroundTheory_Automorphic_ArchWhittaker_isWhit_of_mem
import Theorems.hex_42.hex_09.Thm_GroundTheory_Automorphic_ArchWhittaker_Wt_sub_smul
import Theorems.hex_b7.hex_c4.Thm_GroundTheory_Automorphic_ArchWhittaker_deriv_char_eq
import Theorems.hex_ed.hex_68.Thm_GroundTheory_Automorphic_ArchWhittaker_Lop_mem
import Theorems.hex_66.hex_3b.Thm_GroundTheory_Automorphic_ArchWhittaker_Rop_mem
import Theorems.hex_3e.hex_ed.Thm_GroundTheory_Automorphic_ArchWhittaker_Wt_eq_zero_of_init
import Theorems.hex_76.hex_a4.Thm_GroundTheory_Automorphic_ArchWhittaker_Wt_wronskian
import Theorems.hex_47.hex_04.Thm_GroundTheory_Automorphic_ArchWhittaker_coe_compr_apply
import Theorems.hex_4a.hex_e7.Thm_GroundTheory_Automorphic_ArchWhittaker_expG_lE
import Theorems.hex_8e.hex_78.Thm_GroundTheory_Automorphic_ArchWhittaker_isSm_Rop
import Theorems.hex_d4.hex_11.Thm_GroundTheory_Automorphic_ArchWhittaker_isSm_map
import Theorems.hex_d0.hex_57.Thm_GroundTheory_Automorphic_ArchWhittaker_lT_of
import Theorems.hex_a7.hex_fa.Thm_GroundTheory_Automorphic_ArchWhittaker_topologicalClosure_span_orbit
import Theorems.hex_a6.hex_a0.Thm_GroundTheory_Automorphic_ArchWhittaker_wProjL_apply
import Theorems.hex_4d.hex_17.Thm_GroundTheory_Automorphic_ArchWhittaker_weightSpace_eq_smul
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_2b.hex_26.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsSmoothContinuous_hasDerivAt_map_expG
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_ec.hex_67.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_smoothMap
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_ac.hex_d3.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_eq_zero_of_forall_map_eq_zero
import Theorems.hex_e6.hex_d9.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_lieEquiv_apply
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_ef.hex_d3.Thm_P2M_GroundTheory_Automorphic_ArchWhittaker_isSm_d__322bde858a82
import Theorems.hex_38.hex_ee.Thm_P2M_GroundTheory_Automorphic_ArchWhittaker_norm____le_ab1b79397a6b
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
attribute [local simp] GroundTheory.Automorphic.ArchWhittaker.coe_compr_apply
attribute [local simp] GroundTheory.Automorphic.ArchWhittaker.wProjL_apply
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
open Matrix NormedSpace Complex MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Real InnerProductSpace ContDiff
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {σ : UnitaryRep FiltrationCocycleLiftCriterion H}
namespace GroundTheory.Automorphic.ArchWhittaker
theorem _root_.solution (hσ : σ.IsIrreducible) {ψ : ℝ → ℂ}
    (hmul : ∀ x y, ψ (x + y) = ψ x * ψ y) (hnorm : ∀ x, ‖ψ x‖ = 1) (hne : ∃ x, ψ x ≠ 1) :
    ∃ l₀, whitSpace σ ψ ≤ Submodule.span ℂ {l₀} := by
  by_cases hzero : ∀ l ∈ whitSpace σ ψ, l = 0
  · refine ⟨0, fun l hl => ?_⟩
    rw [hzero l hl]
    exact Submodule.zero_mem _
  push Not at hzero
  obtain ⟨l₀, hl₀W, hl₀⟩ := hzero

  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : hGL2.SmoothFrechet (πσ σ), l₀ w₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hl₀ (ContinuousLinearMap.ext h)
  set L₀ : hGL2.smoothVectors (πσ σ) →ₗ[ℂ] ℂ := toLin l₀ with hL₀
  have hL₀c := isSmoothContinuous_toLin l₀
  have hL₀W := isWhit_of_mem hl₀W
  obtain ⟨w₀', hw₀'⟩ := w₀
  have hd := hL₀c.hasDerivAt_map_expG (norm_πσ_le σ) hw₀' 1 lE
  have e1 : (fun s : ℝ => L₀ (hGL2.smoothMap (πσ σ) hw₀' (1 * hGL2.expG (s • lE)))) =
      fun s => ψ s * L₀ ⟨w₀', hw₀'⟩ := by
    funext s
    rw [one_mul, expG_lE]
    exact hl₀W s ⟨w₀', hw₀'⟩
  rw [e1] at hd
  have hβ : HasDerivAt ψ (L₀ (hGL2.smoothMap (πσ σ) (hGL2.isSmoothVector_derivOp (πσ σ) hw₀' lE) 1) /
      L₀ ⟨w₀', hw₀'⟩) 0 := by
    have := hd.div_const (L₀ ⟨w₀', hw₀'⟩)
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp only
    exact (mul_div_cancel_right₀ (ψ s) (show L₀ ⟨w₀', hw₀'⟩ ≠ 0 from hw₀)).symm
  obtain ⟨θ, hθ, hβθ⟩ := deriv_char_eq hmul hnorm hne hβ
  rw [hβθ] at hβ

  obtain ⟨j, v, v', hvs, hv, hv0, hv's, hv'k, hv'0, htrans⟩ := exists_weight_data hσ hθ hβ
  obtain ⟨α, hα⟩ := weightSpace_eq_smul σ hσ hv hv0
    (by simpa using Lop_mem (isSm_Rop hvs) (Rop_mem hvs hv))

  have hinj : ∀ l ∈ whitSpace σ ψ,
      Wt σ (toLin l) v 0 = 0 →
      Wt σ (toLin l) (dπ σ lH v) 0 = 0 → l = 0 := by
    intro l hlW h0 h1
    set L : hGL2.smoothVectors (πσ σ) →ₗ[ℂ] ℂ := toLin l with hLdef
    have hLc := isSmoothContinuous_toLin l
    have hLW := isWhit_of_mem hlW
    have hWv := Wt_eq_zero_of_init hLc hβ hLW hvs hv hα h0 h1
    have hWv' := htrans L hLc hLW hWv
    have horb := lT_map_eq_zero hσ hLW hvs hv hv0 hv's hv'k hv'0 hWv hWv'
    have hL0 : L = 0 := hGL2.eq_zero_of_forall_map_eq_zero (πσ σ) (norm_πσ_le σ) hLc hvs
      (topologicalClosure_span_orbit hσ hv0) (fun g => by
        rw [← horb g, lT_of (isSm_map σ hvs g)]; rfl)
    ext w
    exact LinearMap.congr_fun hL0 w

  have hT₀ : Wt σ L₀ v 0 ≠ 0 ∨ Wt σ L₀ (dπ σ lH v) 0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hl₀ (hinj l₀ hl₀W h.1 h.2)
  refine ⟨l₀, fun l hlW => ?_⟩
  set Ll : hGL2.smoothVectors (πσ σ) →ₗ[ℂ] ℂ := toLin l
  have hLlc := isSmoothContinuous_toLin l
  have hLlW := isWhit_of_mem hlW
  have hwr := Wt_wronskian hL₀c hLlc hθ hβ hL₀W hLlW hvs hv hα
  set a := Wt σ L₀ v 0
  set b := Wt σ L₀ (dπ σ lH v) 0
  set c := Wt σ Ll v 0
  set d := Wt σ Ll (dπ σ lH v) 0

  obtain ⟨r, hrc, hrd⟩ : ∃ r : ℂ, c = r * a ∧ d = r * b := by
    rcases hT₀ with ha | hb
    · refine ⟨c / a, by field_simp, ?_⟩
      field_simp
      linear_combination hwr
    · refine ⟨d / b, ?_, by field_simp⟩
      field_simp
      linear_combination -hwr
  rw [Submodule.mem_span_singleton]
  refine ⟨r, ?_⟩
  have hmem : l - r • l₀ ∈ whitSpace σ ψ :=
    (whitSpace σ ψ).sub_mem hlW ((whitSpace σ ψ).smul_mem r hl₀W)
  have hz := hinj _ hmem (by
      rw [toLin_sub_smul, Wt_sub_smul hvs, ← hrc]; ring) (by
      rw [toLin_sub_smul, Wt_sub_smul (isSm_dπ σ hvs lH), ← hrd]; ring)
  rw [sub_eq_zero] at hz
  exact hz.symm
end GroundTheory.Automorphic.ArchWhittaker
