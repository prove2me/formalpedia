-- Prove2me | solution 1 for GroundTheory.Automorphic.ProdSmooth.integral_cosetInd_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:34:45.771578+00:00
-- url     : https://prove2.me/submissions/a0f24c67-d72a-4ae9-9751-ea6e88a51820

import Mathlib
import Definitions.hex_47.hex_d4.Def_GroundTheory_AutomorphicForms_DixmierMalliavin
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Definitions.hex_0c.hex_10.Def_GroundTheory_AutomorphicForms_GKModules_Garding
import Definitions.hex_c1.hex_ae.Def_GroundTheory_AutomorphicForms_AdelicDixmierMalliavinProduct
import Theorems.hex_80.hex_dc.Thm_GroundTheory_Automorphic_ProdSmooth_cosetInd_apply
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_2a.hex_17.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_smul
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
theorem _root_.solution [MeasurableSpace B] [BorelSpace B] (μB : Measure B)
    [μB.IsMulLeftInvariant] (V : Subgroup B) (hVo : IsOpen (V : Set B)) (b y : B) :
    ∫ b', cosetInd V b b' * cosetInd V 1 (b'⁻¹ * y) ∂μB = (μB.real V : ℂ) * cosetInd V b y := by
  by_cases hy : b⁻¹ * y ∈ V
  · have h : ∀ b', cosetInd V b b' * cosetInd V 1 (b'⁻¹ * y) = cosetInd V b b' := by
      intro b'
      rw [cosetInd_apply V 1, inv_one, one_mul]
      by_cases hb' : b⁻¹ * b' ∈ V
      · have : b'⁻¹ * y ∈ V := by
          have := V.mul_mem (V.inv_mem hb') hy
          simpa [mul_assoc] using this
        rw [if_pos this, mul_one]
      · rw [cosetInd_apply V b, if_neg hb', zero_mul]
    simp_rw [h]
    rw [cosetInd_apply V b, if_pos hy, mul_one, cosetInd,
      integral_indicator ((hVo.smul b).measurableSet)]
    simp only [Pi.one_apply]
    rw [setIntegral_const, Complex.real_smul, mul_one, measureReal_def, measureReal_def,
      measure_smul]
  · have h : ∀ b', cosetInd V b b' * cosetInd V 1 (b'⁻¹ * y) = 0 := by
      intro b'
      rw [cosetInd_apply V 1, inv_one, one_mul, cosetInd_apply V b]
      by_cases hb' : b⁻¹ * b' ∈ V
      · have : b'⁻¹ * y ∉ V := by
          intro h'
          apply hy
          have := V.mul_mem hb' h'
          simpa [mul_assoc] using this
        rw [if_neg this, mul_zero]
      · rw [if_neg hb', zero_mul]
    simp_rw [h]
    rw [integral_zero, cosetInd_apply V b, if_neg hy, mul_zero]
end GroundTheory.Automorphic.ProdSmooth
