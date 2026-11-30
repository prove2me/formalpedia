-- Prove2me | solution 1 for GroundTheory.Automorphic.ProdSmooth.IsSumConv.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:33:12.271105+00:00
-- url     : https://prove2.me/submissions/c934a2d9-a4c0-4370-bd23-2c6ab5065172

import Mathlib
import Definitions.hex_47.hex_d4.Def_GroundTheory_AutomorphicForms_DixmierMalliavin
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Definitions.hex_0c.hex_10.Def_GroundTheory_AutomorphicForms_GKModules_Garding
import Definitions.hex_c1.hex_ae.Def_GroundTheory_AutomorphicForms_AdelicDixmierMalliavinProduct
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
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
variable (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (P : (G → ℂ) → Prop)
namespace GroundTheory.Automorphic.ProdSmooth
namespace IsSumConv
theorem _root_.solution {F₁ F₂ : G → ℂ} (h₁ : IsSumConv μ P F₁) (h₂ : IsSumConv μ P F₂) :
    IsSumConv μ P (F₁ + F₂) := by
  obtain ⟨n₁, φ₁, ψ₁, hP₁, hF₁⟩ := h₁
  obtain ⟨n₂, φ₂, ψ₂, hP₂, hF₂⟩ := h₂
  refine ⟨n₁ + n₂, Fin.append φ₁ φ₂, Fin.append ψ₁ ψ₂, fun i => ?_, fun x => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa only [Fin.append_left] using hP₁ i
    · simpa only [Fin.append_right] using hP₂ i
  · rw [Fin.sum_univ_add, Pi.add_apply, hF₁ x, hF₂ x]
    simp only [Fin.append_left, Fin.append_right]
end IsSumConv
end GroundTheory.Automorphic.ProdSmooth
