-- Prove2me | solution 1 for GlobalTheory.VB.exists_line_subsheaf_split_at_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:18:01.299482+00:00
-- url     : https://prove2.me/submissions/76ed45ee-3792-455c-9819-e249e5a0cdaf

import Mathlib
import Definitions.hex_14.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemChart
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallySubsingletonCohTwistZOfIsProjOver
import Definitions.hex_14.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOneSubbundleSplitAtPoints
import Theorems.hex_eb.hex_ee.Thm_GlobalTheory_VB_exists_forall_isUnit_sum_mul
import Theorems.hex_75.hex_db.Thm_GlobalTheory_VB_exists_retraction_of_isUnit
import Theorems.hex_0a.hex_bd.Thm_GlobalTheory_VB_stalkLinear_finset_sum
import Theorems.hex_04.hex_c3.Thm_GlobalTheory_VB_stalkLinear_smulHom_apply
import Theorems.hex_c0.hex_18.Thm_GlobalTheory_VB_eq_top_of_epi_sigma
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_VB_IsTorsionFree_mono_of_injective_generic
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_80.hex_85.Thm_GlobalTheory_IsAmpleLB_eventually_exists_epi_sigma
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_48.hex_3e.Thm_GlobalTheory_VB_IsVB_isFiniteQC
import Theorems.hex_b5.hex_a5.Thm_GlobalTheory_VB_IsVB_isTorsionFree
import Theorems.hex_5e.hex_5b.Thm_GlobalTheory_VB_IsVB_nonempty_basis_stalk
import Theorems.hex_49.hex_30.Thm_GlobalTheory_VB_isVB_toMod
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.QCoh
open GlobalTheory GlobalTheory.VB
variable {X : Scheme.{0}} {F G : X.Modules}
namespace GlobalTheory.VB
theorem _root_.solution : ∀ (κ : Type) [Field κ] [Infinite κ] (C : Scheme.{0})
    [Algebra κ Γ(C, ⊤)] [IsIntegral C], IsProjOver (strHom κ C) → ∀ (F : C.Modules) (r : ℕ),
    IsVB F (r + 1) → ∀ S : Set C, S.Finite → ∃ (G : C.Modules) (φ : G ⟶ F), IsVB G 1 ∧ Mono φ ∧
      ∀ x ∈ S, ∃ ρ : (F.presheaf.stalk x :) →ₗ[C.presheaf.stalk x] (G.presheaf.stalk x :),
        ρ ∘ₗ GlobalTheory.QCoh.stalkLinear φ x = LinearMap.id := by
  intro κ _ _ C _ _ hp F r hF S hS
  obtain ⟨_, A, hA⟩ := isProper_and_exists_isAmpleLB_of_isProjOver hp
  have := hF.isFiniteQC
  obtain ⟨n, k, φ, hφ⟩ := (hA.eventually_exists_epi_sigma F).exists
  have hG := isVB_toMod (Twist.isLB_lbZPow hA.isLB (-n))
  generalize GlobalTheory.LB.toMod (lbZPow A (-n)) = G at φ hφ hG
  let ψ : Fin k → (G ⟶ F) := fun i => Sigma.ι (fun _ : Fin k => G) i ≫ φ
  have b := fun x => (hF.nonempty_basis_stalk x).some
  have g := fun x => (hG.nonempty_basis_stalk x).some
  let T : Set C := insert (genericPoint C) S
  have : Finite T := (hS.insert _).to_subtype
  obtain ⟨c, hc⟩ := exists_forall_isUnit_sum_mul (fun x : T => C.presheaf.stalk x.1)
    (fun x => (C.presheaf.germ ⊤ x.1 trivial).hom.comp (algebraMap κ Γ(C, ⊤)))
    (fun x i => (b x.1).coord 0 (stalkLinear (ψ i) x.1 (g x.1 0))) fun x => by
      by_contra! H
      have h := eq_top_of_epi_sigma φ x.1
        (Submodule.comap ((b x.1).coord 0) (IsLocalRing.maximalIdeal (C.presheaf.stalk x.1)))
        fun i t => by
          rw [Submodule.mem_comap, ← (g x.1).sum_repr t, Fin.sum_univ_one, map_smul, map_smul]
          exact Ideal.mul_mem_left _ _ (H i)
      have h1 := h.ge (Submodule.mem_top (x := b x.1 0))
      rw [Submodule.mem_comap, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_eq_same] at h1
      exact h1 isUnit_one
  let α : G ⟶ F := ∑ i, ψ i ≫ smulHom F (algebraMap κ Γ(C, ⊤) (c i))
  have key : ∀ x ∈ T, ∃ ρ : (F.presheaf.stalk x :) →ₗ[C.presheaf.stalk x] (G.presheaf.stalk x :),
      ρ ∘ₗ stalkLinear α x = LinearMap.id := fun x hx => by
    refine exists_retraction_of_isUnit (g x) _ ((b x).coord 0) ?_
    convert hc ⟨x, hx⟩ using 1
    rw [stalkLinear_finset_sum, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [stalkLinear_comp, LinearMap.comp_apply, stalkLinear_smulHom_apply, map_smul]
    rfl
  refine ⟨G, α, hG, hG.isTorsionFree.mono_of_injective_generic α ?_,
    fun x hx => key x (Set.mem_insert_of_mem _ hx)⟩
  obtain ⟨ρ, hρ⟩ := key _ (Set.mem_insert _ _)
  exact LinearMap.injective_of_comp_eq_id _ _ hρ
end GlobalTheory.VB
