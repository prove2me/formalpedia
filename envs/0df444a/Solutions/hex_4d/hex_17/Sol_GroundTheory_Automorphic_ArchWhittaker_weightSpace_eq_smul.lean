-- Prove2me | solution 1 for GroundTheory.Automorphic.ArchWhittaker.weightSpace_eq_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:17:56.425132+00:00
-- url     : https://prove2.me/submissions/8bc4c01a-9d0a-4101-9440-646ebd719335

import Mathlib
import Definitions.hex_39.hex_eb.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Weights
import Definitions.hex_4d.hex_f2.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_MultOne
import Theorems.hex_b8.hex_d5.Thm_GroundTheory_Automorphic_ArchWhittaker_eq_smul_one_of_commute
import Theorems.hex_10.hex_e4.Thm_GroundTheory_Automorphic_ArchWhittaker_eq_zero_of_forall_inner_map
import Theorems.hex_a6.hex_a0.Thm_GroundTheory_Automorphic_ArchWhittaker_wProjL_apply
import Theorems.hex_47.hex_04.Thm_GroundTheory_Automorphic_ArchWhittaker_coe_compr_apply
import Theorems.hex_3d.hex_9f.Thm_GroundTheory_Automorphic_ArchWhittaker_inner_compr
import Theorems.hex_27.hex_41.Thm_GroundTheory_Automorphic_ArchWhittaker_star_compr
import Theorems.hex_f4.hex_d7.Thm_GroundTheory_Automorphic_ArchWhittaker_compr_comm
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_ec.hex_67.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_smoothMap
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_e6.hex_d9.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_lieEquiv_apply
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


attribute [local simp] GroundTheory.Automorphic.ArchWhittaker.wProjL_apply
attribute [local simp] GroundTheory.Automorphic.ArchWhittaker.coe_compr_apply

set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace Complex MeasureTheory intervalIntegral Filter Topology Set
open ContinuousLinearMap
open scoped Matrix.Norms.L2Operator Real InnerProductSpace ComplexConjugate ComplexStarModule
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (σ : UnitaryRep FiltrationCocycleLiftCriterion H)
namespace GroundTheory.Automorphic.ArchWhittaker
theorem _root_.solution (hσ : σ.IsIrreducible) {j : ℤ} {x : H} (hx : x ∈ weightSpace σ j)
    (hx0 : x ≠ 0) {y : H} (hy : y ∈ weightSpace σ j) : ∃ c : ℂ, y = c • x := by
  set V := weightSpace σ j
  set xV : V := ⟨x, hx⟩
  have hxV : xV ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
  have : Nontrivial V := ⟨⟨xV, 0, hxV⟩⟩
  set S : Set (V →L[ℂ] V) := range (compr σ j) with hS
  have hirr : ∀ W : Submodule ℂ V, IsClosed (W : Set V) → (∀ s ∈ S, ∀ v ∈ W, s v ∈ W) →
      W = ⊥ ∨ W = ⊤ := by
    intro W hWc hWinv
    by_cases hW : W = ⊥
    · exact Or.inl hW
    right
    obtain ⟨x', hx'W, hx'0⟩ := (Submodule.ne_bot_iff W).1 hW
    have : CompleteSpace W := hWc.completeSpace_coe
    rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
    intro y' hy'
    rw [Submodule.mem_bot]
    apply Subtype.ext
    refine eq_zero_of_forall_inner_map hσ (x := (x' : H)) (fun h => hx'0 (Subtype.ext h)) fun g => ?_
    rw [← inner_compr, ← Submodule.coe_inner]
    exact Submodule.inner_left_of_mem_orthogonal (hWinv _ ⟨g, rfl⟩ x' hx'W) hy'
  have hstar : ∀ s ∈ S, star s ∈ S := by
    rintro _ ⟨g, rfl⟩
    exact ⟨g⁻¹, (star_compr σ j g).symm⟩
  have hcomm : ∀ s ∈ S, ∀ t ∈ S, Commute s t := by
    rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩
    exact compr_comm σ j g h
  have hscal : ∀ g, ∃ c : ℂ, compr σ j g = c • (1 : V →L[ℂ] V) := fun g =>
    eq_smul_one_of_commute hirr hstar hcomm ⟨g, rfl⟩
  set c : ℂ := ⟪x, y⟫_ℂ / ⟪x, x⟫_ℂ with hc
  refine ⟨c, ?_⟩
  have hxx : ⟪x, x⟫_ℂ ≠ 0 := inner_self_ne_zero.2 hx0
  set y' : H := y - c • x with hy'
  have hy'V : y' ∈ V := V.sub_mem hy (V.smul_mem c hx)
  have horth : ⟪y', x⟫_ℂ = 0 := by
    rw [← inner_conj_symm, hy', inner_sub_right, inner_smul_right, hc,
      div_mul_cancel₀ _ hxx, sub_self, map_zero]
  have hzero : y' = 0 := by
    refine eq_zero_of_forall_inner_map hσ hx0 fun g => ?_
    obtain ⟨cg, hcg⟩ := hscal g
    have := inner_compr σ j g xV ⟨y', hy'V⟩
    simp only at this
    rw [← this, hcg]
    simp [xV, horth]
  rw [hy', sub_eq_zero] at hzero
  exact hzero
end GroundTheory.Automorphic.ArchWhittaker
