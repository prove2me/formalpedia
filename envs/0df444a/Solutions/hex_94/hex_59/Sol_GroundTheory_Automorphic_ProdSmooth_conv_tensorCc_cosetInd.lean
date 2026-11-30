-- Prove2me | solution 1 for GroundTheory.Automorphic.ProdSmooth.conv_tensorCc_cosetInd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:49:35.753782+00:00
-- url     : https://prove2.me/submissions/0a5618bc-35be-4bc2-aae0-e7bd25488dfe

import Mathlib
import Definitions.hex_47.hex_d4.Def_GroundTheory_AutomorphicForms_DixmierMalliavin
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Definitions.hex_0c.hex_10.Def_GroundTheory_AutomorphicForms_GKModules_Garding
import Definitions.hex_c1.hex_ae.Def_GroundTheory_AutomorphicForms_AdelicDixmierMalliavinProduct
import Theorems.hex_0c.hex_2e.Thm_GroundTheory_Automorphic_ProdSmooth_secondCountableTopology_right
import Theorems.hex_9a.hex_f2.Thm_GroundTheory_Automorphic_ProdSmooth_locallyCompactSpace_left
import Theorems.hex_9e.hex_37.Thm_GroundTheory_Automorphic_ProdSmooth_locallyCompactSpace_right
import Theorems.hex_62.hex_d0.Thm_GroundTheory_Automorphic_ProdSmooth_integral_cosetInd_mul
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_a1.hex_00.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernelC_apply
import Theorems.hex_e8.hex_2a.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernel_mk
import Theorems.hex_da.hex_3b.Thm_GroundTheory_Automorphic_RightCosetSpace_rightRegular_apply
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_72.hex_ec.Thm_GroundTheory_Automorphic_UnitaryRep_directSum_apply
import Theorems.hex_1f.hex_c6.Thm_GroundTheory_Automorphic_conv_apply
import Theorems.hex_a4.hex_79.Thm_GroundTheory_Automorphic_secondCountableTopology_subgroup_units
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
theorem _root_.solution (e : G ≃ₜ* A × B) (μ : Measure G) [μ.IsHaarMeasure]
    [MeasurableSpace A] [BorelSpace A] [MeasurableSpace B] [BorelSpace B]
    (μA : Measure A) [μA.IsHaarMeasure] (μB : Measure B) [μB.IsHaarMeasure] (c : NNReal)
    (hc : ∀ F : G → ℂ, ∫ x, F x ∂μ = (c : ℂ) * ∫ p, F (e.symm p) ∂(μA.prod μB))
    (V : Subgroup B) (hVo : IsOpen (V : Set B)) (hVc : IsCompact (V : Set B)) (b : B)
    {u u' : A → ℂ} (hu : Continuous u) (hu' : Continuous u') (huc : HasCompactSupport u)
    (huc' : HasCompactSupport u') (x : G) :
    conv μ (tensorCc e u (cosetInd V b) hu (continuous_cosetInd V hVo b) huc
        (hasCompactSupport_cosetInd V hVc b))
      (tensorCc e u' (cosetInd V 1) hu' (continuous_cosetInd V hVo 1) huc'
        (hasCompactSupport_cosetInd V hVc 1)) x =
      (c : ℂ) * (groupConv μA u u' (e x).1 * ((μB.real V : ℂ) * cosetInd V b (e x).2)) := by
  have : SecondCountableTopology A := secondCountableTopology_subgroup_units A
  have : SecondCountableTopology B := secondCountableTopology_right e
  have : LocallyCompactSpace A := locallyCompactSpace_left e
  have : LocallyCompactSpace B := locallyCompactSpace_right e
  rw [conv_apply, hc]
  congr 1
  have h : ∀ p : A × B, tensorCc e u (cosetInd V b) hu (continuous_cosetInd V hVo b) huc
        (hasCompactSupport_cosetInd V hVc b) (e.symm p) *
      tensorCc e u' (cosetInd V 1) hu' (continuous_cosetInd V hVo 1) huc'
        (hasCompactSupport_cosetInd V hVc 1) ((e.symm p)⁻¹ * x) =
      (u p.1 * u' (p.1⁻¹ * (e x).1)) * (cosetInd V b p.2 * cosetInd V 1 (p.2⁻¹ * (e x).2)) := by
    intro p
    change tensorFun e u (cosetInd V b) (e.symm p) *
      tensorFun e u' (cosetInd V 1) ((e.symm p)⁻¹ * x) = _
    have hx : e ((e.symm p)⁻¹ * x) = p⁻¹ * e x := by
      rw [map_mul, map_inv, ContinuousMulEquiv.apply_symm_apply]
    simp only [tensorFun, hx, ContinuousMulEquiv.apply_symm_apply, Prod.fst_mul, Prod.snd_mul,
      Prod.fst_inv, Prod.snd_inv]
    ring
  simp_rw [h]
  rw [integral_prod_mul (fun a : A => u a * u' (a⁻¹ * (e x).1))
    (fun b' : B => cosetInd V b b' * cosetInd V 1 (b'⁻¹ * (e x).2)),
    integral_cosetInd_mul μB V hVo b (e x).2]
  rfl
end GroundTheory.Automorphic.ProdSmooth
