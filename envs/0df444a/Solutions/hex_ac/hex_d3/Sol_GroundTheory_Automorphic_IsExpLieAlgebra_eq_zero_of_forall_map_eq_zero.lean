-- Prove2me | solution 1 for GroundTheory.Automorphic.IsExpLieAlgebra.eq_zero_of_forall_map_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:07:59.897138+00:00
-- url     : https://prove2.me/submissions/61015f3f-0efb-4349-b66f-446625baa1c3

import Mathlib
import Definitions.hex_4d.hex_f2.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_MultOne
import Definitions.hex_25.hex_6e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Density
import Theorems.hex_d0.hex_44.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_wordOp_integrated
import Theorems.hex_dc.hex_a0.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_exists_wordOp_integrated
import Theorems.hex_2b.hex_02.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_norm_integrated_le
import Theorems.hex_56.hex_91.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_integrated_add
import Theorems.hex_ee.hex_25.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_integrated_smul
import Theorems.hex_45.hex_6d.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_integral_pi_apply
import Theorems.hex_47.hex_04.Thm_GroundTheory_Automorphic_ArchWhittaker_coe_compr_apply
import Theorems.hex_a6.hex_a0.Thm_GroundTheory_Automorphic_ArchWhittaker_wProjL_apply
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_ec.hex_67.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_smoothMap
import Theorems.hex_86.hex_17.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_continuous_wordOp_map
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_f9.hex_a0.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_isSmoothVector_integrated
import Theorems.hex_e6.hex_d9.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_lieEquiv_apply
import Theorems.hex_bc.hex_65.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_locallyCompactSpace
import Theorems.hex_dd.hex_7e.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_wordOp_add
import Theorems.hex_6f.hex_48.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_wordOp_smul
import Theorems.hex_e7.hex_11.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_wordOp_sub
import Theorems.hex_2a.hex_17.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_smul
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_d9.hex_65.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_mono
import Theorems.hex_d1.hex_49.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_smul
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_00.hex_bd.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_smul
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_85.hex_ad.Thm_GroundTheory_Automorphic_Sobolev_OpBound_mono
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_56.hex_09.Thm_GroundTheory_Automorphic_UnitaryRep_IsInvariant_topologicalClosure
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_a4.hex_79.Thm_GroundTheory_Automorphic_secondCountableTopology_subgroup_units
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
open GroundTheory GroundTheory.Automorphic
open MeasureTheory NormedSpace Set Filter Topology Metric
open scoped ContDiff InnerProductSpace Manifold
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.IsExpLieAlgebra
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
variable {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} (h : IsExpLieAlgebra G 𝔤)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable (π : BanachRep G E)
namespace GroundTheory.Automorphic.IsExpLieAlgebra
theorem _root_.solution (hπ : ∀ g, ‖π g‖ ≤ 1)
    {l : h.smoothVectors π →ₗ[ℂ] ℂ} (hl : h.IsSmoothContinuous π l) {v : E}
    (hv : h.IsSmoothVector π v)
    (hdense : (Submodule.span ℂ (range fun g => π g v)).topologicalClosure = ⊤)
    (hvan : ∀ g, l (h.smoothMap π hv g) = 0) : l = 0 := by
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  have := h.locallyCompactSpace
  have := secondCountableTopology_subgroup_units G
  set μ : Measure G := Measure.haar
  obtain ⟨s, C, hC⟩ := hl

  let J : h.smoothVectors π →ₗ[ℂ] (s → E) :=
    { toFun := fun w Y => h.wordOp π Y.1.2 (w : E)
      map_add' := fun w w' => by
        funext Y; simp only [Submodule.coe_add, Pi.add_apply]; exact h.wordOp_add π w.2 w'.2 _
      map_smul' := fun c w => by
        funext Y; simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply]
        exact h.wordOp_smul π w.2 c _ }
  have hJ : ∀ w, J w = fun Y => h.wordOp π Y.1.2 (w : E) := fun _ => rfl
  have hbd : ∀ w, ‖l w‖ ≤ |C| * s.card * ‖J w‖ := by
    intro w
    refine (hC w).trans ?_
    calc C * ∑ Y ∈ s, ‖h.wordOp π Y.2 (w : E)‖ ≤ |C| * ∑ Y ∈ s, ‖h.wordOp π Y.2 (w : E)‖ :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      _ ≤ |C| * ∑ _Y ∈ s, ‖J w‖ := by
          gcongr with Y hY
          exact norm_le_pi_norm (J w) ⟨Y, hY⟩
      _ = |C| * s.card * ‖J w‖ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hker : LinearMap.ker J ≤ LinearMap.ker l := by
    intro w hw
    rw [LinearMap.mem_ker] at hw ⊢
    have := hbd w
    rw [hw, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.1 this
  let Λ₀ : LinearMap.range J →ₗ[ℂ] ℂ :=
    ((LinearMap.ker J).liftQ l hker).comp (J.quotKerEquivRange.symm : LinearMap.range J ≃ₗ[ℂ] _).toLinearMap
  have hΛ₀ : ∀ w, Λ₀ ⟨J w, LinearMap.mem_range_self J w⟩ = l w := by
    intro w
    have : (J.quotKerEquivRange.symm ⟨J w, LinearMap.mem_range_self J w⟩) =
        Submodule.Quotient.mk w := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    simp only [Λ₀, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, this,
      Submodule.liftQ_apply]
  let Λ₀c : LinearMap.range J →L[ℂ] ℂ := Λ₀.mkContinuous (|C| * s.card) (by
    rintro ⟨z, w, rfl⟩
    rw [hΛ₀]
    exact hbd w)
  obtain ⟨Λ, hΛ, -⟩ := exists_extension_norm_eq (LinearMap.range J) Λ₀c
  have hlΛ : ∀ w, l w = Λ (J w) := fun w => by
    rw [← hΛ₀ w]
    exact (hΛ ⟨J w, LinearMap.mem_range_self J w⟩).symm

  have hint_orbit : ∀ (f : G → ℂ) (hf : h.IsTestFunction f) (w : E) (hw : h.IsSmoothVector π w),
      l ⟨π.integrated μ f w, h.isSmoothVector_integrated π μ hf w⟩ =
        ∫ g, f g * l (h.smoothMap π hw g) ∂μ := by
    intro f hf w hw
    have hJc : Continuous fun g => J (h.smoothMap π hw g) :=
      continuous_pi fun Y => h.continuous_wordOp_map π hπ hw Y.1.2
    have hFint : Integrable (fun g => f g • J (h.smoothMap π hw g)) μ :=
      ((hf.continuous h).smul hJc).integrable_of_hasCompactSupport hf.2.smul_right
    have hJint : J ⟨π.integrated μ f w, h.isSmoothVector_integrated π μ hf w⟩ =
        ∫ g, f g • J (h.smoothMap π hw g) ∂μ := by
      funext Y
      rw [integral_pi_apply hFint Y, hJ]
      exact h.wordOp_integrated π μ hπ hw hf Y.1.2
    rw [hlΛ, hJint, ← Λ.integral_comp_comm hFint]
    congr 1; funext g
    rw [map_smul, smul_eq_mul, ← hlΛ]

  have hvanish : ∀ (f : G → ℂ) (hf : h.IsTestFunction f) (x : E),
      l ⟨π.integrated μ f x, h.isSmoothVector_integrated π μ hf x⟩ = 0 := by
    intro f hf
    choose fY hfY hfYeq using fun Y : s => h.exists_wordOp_integrated π μ hπ hf Y.1.2
    set B : ℝ := ∑ Y : s, ∫ g, ‖fY Y g‖ ∂μ with hB
    let T : E →ₗ[ℂ] (s → E) :=
      { toFun := fun x Y => π.integrated μ (fY Y) x
        map_add' := fun x y => by funext Y; exact h.integrated_add π (hfY Y) x y
        map_smul' := fun c x => by funext Y; exact integrated_smul π (fY Y) c x }
    have hTb : ∀ x, ‖T x‖ ≤ B * ‖x‖ := by
      intro x
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun Y => ?_
      refine (h.norm_integrated_le π μ hπ (hfY Y) x).trans ?_
      gcongr
      exact Finset.single_le_sum (f := fun Y : s => ∫ g, ‖fY Y g‖ ∂μ)
        (fun Y _ => integral_nonneg fun g => norm_nonneg _) (Finset.mem_univ Y)
    let L : E →L[ℂ] ℂ := Λ.comp (T.mkContinuous B hTb)
    have hL : ∀ x, L x = l ⟨π.integrated μ f x, h.isSmoothVector_integrated π μ hf x⟩ := by
      intro x
      rw [hlΛ]
      show Λ (T x) = _
      congr 1
      funext Y
      exact (hfYeq Y x).symm
    have horb : ∀ g, L (π g v) = 0 := by
      intro g
      have hw : h.IsSmoothVector π (π g v) := h.isSmoothVector_map π hv g
      rw [hL, hint_orbit f hf (π g v) hw]
      have : ∀ g', l (h.smoothMap π hw g') = 0 := by
        intro g'
        have e : h.smoothMap π hw g' = h.smoothMap π hv (g' * g) := by
          apply Subtype.ext; simp
        rw [e, hvan]
      simp [this]
    have hker : Submodule.span ℂ (range fun g => π g v) ≤ LinearMap.ker (L : E →ₗ[ℂ] ℂ) := by
      rw [Submodule.span_le]
      rintro _ ⟨g, rfl⟩
      exact horb g
    have hcl := Submodule.topologicalClosure_minimal _ hker L.isClosed_ker
    rw [hdense] at hcl
    intro x
    rw [← hL]
    exact hcl Submodule.mem_top

  ext ⟨w, hw⟩
  simp only [LinearMap.zero_apply]
  have hbound : ∀ ε > 0, ‖l ⟨w, hw⟩‖ ≤ |C| * s.card * ε := by
    intro ε hε
    have hev : ∀ᶠ g in 𝓝 (1 : G), ∀ Y ∈ s, ‖h.wordOp π Y.2 (π g w) - h.wordOp π Y.2 w‖ < ε := by
      rw [Finset.eventually_all]
      intro Y _
      have hc := (h.continuous_wordOp_map π hπ hw Y.2).continuousAt (x := (1 : G))
      rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero] at hc
      simp only [BanachRep.map_one_apply] at hc
      exact hc.eventually (gt_mem_nhds hε)
    let _ := h.chartedSpace
    have := h.isManifold ∞
    obtain ⟨b, -, hbU⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, 𝔤)) (1 : G)).mem_iff.1 hev
    set c : ℝ := ∫ g, b g ∂μ with hcdef
    have hc : 0 < c := b.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      b.hasCompactSupport (fun x => b.nonneg) (x := 1) (by rw [b.eq_one]; exact one_ne_zero)
    set f : G → ℂ := fun g => ((c⁻¹ * b g : ℝ) : ℂ) with hfdef
    have hsupp : Function.support f ⊆ Function.support b := by
      intro g hg hb; apply hg; simp [hfdef, hb]
    have hf : h.IsTestFunction f := by
      refine ⟨?_, b.hasCompactSupport.mono hsupp⟩
      set L' : ℝ →L[ℝ] ℂ := c⁻¹ • Complex.ofRealCLM
      have e : f = L' ∘ b := by funext g; simp [L', hfdef]
      rw [e]
      exact L'.contDiff.comp_contMDiff b.contMDiff
    have hfint : Integrable f μ := (hf.continuous h).integrable_of_hasCompactSupport hf.2
    have hint1 : ∫ g, f g ∂μ = 1 := by
      show ∫ g, ((c⁻¹ * b g : ℝ) : ℂ) ∂μ = 1
      rw [integral_complex_ofReal, integral_const_mul, ← hcdef, inv_mul_cancel₀ hc.ne',
        Complex.ofReal_one]
    have hnormf : ∀ g, ‖f g‖ = c⁻¹ * b g := fun g => by
      rw [hfdef, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 hc.le) b.nonneg)]
    have hz := h.isSmoothVector_integrated π μ hf w
    have h0 := hvanish f hf w
    have hdiff : l ⟨w, hw⟩ = l ⟨w - π.integrated μ f w, (h.smoothVectors π).sub_mem hw hz⟩ := by
      have : (⟨w - π.integrated μ f w, (h.smoothVectors π).sub_mem hw hz⟩ : h.smoothVectors π) =
          ⟨w, hw⟩ - ⟨π.integrated μ f w, hz⟩ := rfl
      rw [this, map_sub, h0, sub_zero]
    rw [hdiff]
    refine (hC _).trans ?_
    calc C * ∑ Y ∈ s, ‖h.wordOp π Y.2 (w - π.integrated μ f w)‖
        ≤ |C| * ∑ Y ∈ s, ‖h.wordOp π Y.2 (w - π.integrated μ f w)‖ :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      _ ≤ |C| * ∑ _Y ∈ s, ε := by
          gcongr with Y hY
          rw [h.wordOp_sub π hw hz, h.wordOp_integrated π μ hπ hw hf]
          have hiY : Integrable (fun g => f g • h.wordOp π Y.2 (π g w)) μ :=
            ((hf.continuous h).smul (h.continuous_wordOp_map π hπ hw Y.2)).integrable_of_hasCompactSupport
              hf.2.smul_right
          have e : h.wordOp π Y.2 w - ∫ g, f g • h.wordOp π Y.2 (π g w) ∂μ =
              ∫ g, f g • (h.wordOp π Y.2 w - h.wordOp π Y.2 (π g w)) ∂μ := by
            simp_rw [smul_sub]
            rw [integral_sub (hfint.smul_const _) hiY, integral_smul_const, hint1, one_smul]
          rw [e]
          have hb : ∀ g, ‖f g • (h.wordOp π Y.2 w - h.wordOp π Y.2 (π g w))‖ ≤ (c⁻¹ * b g) * ε := by
            intro g
            rw [norm_smul, hnormf]
            by_cases hbg : b g = 0
            · simp [hbg]
            · refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (inv_nonneg.2 hc.le) b.nonneg)
              have := hbU (subset_tsupport _ hbg) Y hY
              rw [norm_sub_rev]
              exact this.le
          calc ‖∫ g, f g • (h.wordOp π Y.2 w - h.wordOp π Y.2 (π g w)) ∂μ‖
              ≤ ∫ g, (c⁻¹ * b g) * ε ∂μ :=
                norm_integral_le_of_norm_le ((b.continuous.integrable_of_hasCompactSupport
                  b.hasCompactSupport).const_mul c⁻¹ |>.mul_const _) (Eventually.of_forall hb)
            _ = ε := by
                rw [integral_mul_const, integral_const_mul, ← hcdef, inv_mul_cancel₀ hc.ne', one_mul]
      _ = |C| * s.card * ε := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  by_contra hne
  have hpos : 0 < ‖l ⟨w, hw⟩‖ := norm_pos_iff.2 hne
  set K := |C| * s.card with hK
  have hK0 : 0 ≤ K := by positivity
  have := hbound (‖l ⟨w, hw⟩‖ / (2 * (K + 1))) (by positivity)
  have h2 : K * (‖l ⟨w, hw⟩‖ / (2 * (K + 1))) < ‖l ⟨w, hw⟩‖ := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  linarith
end GroundTheory.Automorphic.IsExpLieAlgebra
