-- Prove2me | solution 1 for GroundTheory.Automorphic.ProdSmooth.isSumConv_tensorFun_groupConv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:15:35.228018+00:00
-- url     : https://prove2.me/submissions/aa33a548-6844-43e3-9bb9-ea3312926baa

import Mathlib
import Definitions.hex_47.hex_d4.Def_GroundTheory_AutomorphicForms_DixmierMalliavin
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Definitions.hex_0c.hex_10.Def_GroundTheory_AutomorphicForms_GKModules_Garding
import Definitions.hex_c1.hex_ae.Def_GroundTheory_AutomorphicForms_AdelicDixmierMalliavinProduct
import Theorems.hex_68.hex_cc.Thm_GroundTheory_Automorphic_ProdSmooth_t2Space_right
import Theorems.hex_9e.hex_37.Thm_GroundTheory_Automorphic_ProdSmooth_locallyCompactSpace_right
import Theorems.hex_c4.hex_f0.Thm_GroundTheory_Automorphic_ProdSmooth_exists_integral_eq_mul_integral_prod
import Theorems.hex_94.hex_59.Thm_GroundTheory_Automorphic_ProdSmooth_conv_tensorCc_cosetInd
import Theorems.hex_fe.hex_b1.Thm_GroundTheory_Automorphic_ProdSmooth_isSmooth_tensorFun
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_a1.hex_00.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernelC_apply
import Theorems.hex_e8.hex_2a.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernel_mk
import Theorems.hex_da.hex_3b.Thm_GroundTheory_Automorphic_RightCosetSpace_rightRegular_apply
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_72.hex_ec.Thm_GroundTheory_Automorphic_UnitaryRep_directSum_apply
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
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.derivLie_apply
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernelC_apply
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernel_mk
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.rightRegular_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.directSum_apply
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a



set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open scoped Manifold ContDiff Topology
open Set MeasureTheory Measure Topology Pointwise
set_option linter.unusedSectionVars false
noncomputable section
open GroundTheory.Automorphic.ProdSmooth
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
  {A : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸}
  {B : Type*} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G]
namespace GroundTheory.Automorphic.ProdSmooth
theorem _root_.solution (h : IsExpLieAlgebra A 𝔤) (e : G ≃ₜ* A × B)
    (μ : Measure G) [μ.IsHaarMeasure] [MeasurableSpace A] [BorelSpace A] (μA : Measure A)
    [μA.IsHaarMeasure] {φ ψ : A → ℂ} (hφ : letI := h.chartedSpace; ContMDiff 𝓘(ℝ, 𝔤) 𝓘(ℝ, ℂ) ∞ φ)
    (hφc : HasCompactSupport φ) (hψ : letI := h.chartedSpace; ContMDiff 𝓘(ℝ, 𝔤) 𝓘(ℝ, ℂ) ∞ ψ)
    (hψc : HasCompactSupport ψ) (V : Subgroup B) (hVo : IsOpen (V : Set B))
    (hVc : IsCompact (V : Set B)) (b : B) :
    IsSumConv μ (IsSmooth h e) (tensorFun e (groupConv μA φ ψ) (cosetInd V b)) := by
  have : LocallyCompactSpace B := locallyCompactSpace_right e
  have : T2Space B := t2Space_right e
  borelize B
  let μB : Measure B := Measure.haar
  obtain ⟨c, hc0, hc⟩ := exists_integral_eq_mul_integral_prod e μ μA μB
  have hV0 : (μB.real V : ℂ) ≠ 0 := by
    have h1 : μB V ≠ 0 := (hVo.measure_pos μB ⟨1, V.one_mem⟩).ne'
    have h2 : μB V ≠ ⊤ := hVc.measure_lt_top.ne
    rw [measureReal_def]
    exact_mod_cast (ENNReal.toReal_pos h1 h2).ne'
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc0
  set s : ℂ := ((c : ℂ) * (μB.real V : ℂ))⁻¹ with hs
  let φ' : A → ℂ := fun a => s * φ a
  have hφ'c : Continuous φ' := continuous_const.mul (by let := h.chartedSpace; exact hφ.continuous)
  have hφ'cs : HasCompactSupport φ' := hφc.mul_left
  have hφ's : letI := h.chartedSpace; ContMDiff 𝓘(ℝ, 𝔤) 𝓘(ℝ, ℂ) ∞ φ' := by
    let := h.chartedSpace
    exact ((contDiff_const.mul contDiff_id : ContDiff ℝ ∞ fun z : ℂ => s * z)).contMDiff.comp hφ
  have hψc' : Continuous ψ := by let := h.chartedSpace; exact hψ.continuous
  refine ⟨1, fun _ => tensorCc e φ' (cosetInd V b) hφ'c (continuous_cosetInd V hVo b) hφ'cs
      (hasCompactSupport_cosetInd V hVc b),
    fun _ => tensorCc e ψ (cosetInd V 1) hψc' (continuous_cosetInd V hVo 1) hψc
      (hasCompactSupport_cosetInd V hVc 1),
    fun _ => ⟨isSmooth_tensorFun h e hφ's V hVo hVc b, isSmooth_tensorFun h e hψ V hVo hVc 1⟩,
    fun x => ?_⟩
  rw [Fin.sum_univ_one, conv_tensorCc_cosetInd e μ μA μB c hc V hVo hVc b _ _ _ _ x]
  have hg : groupConv μA φ' ψ (e x).1 = s * groupConv μA φ ψ (e x).1 := by
    simp only [groupConv, φ', mul_assoc]
    exact integral_const_mul _ _
  rw [hg, tensorFun, hs]
  field_simp
end GroundTheory.Automorphic.ProdSmooth
