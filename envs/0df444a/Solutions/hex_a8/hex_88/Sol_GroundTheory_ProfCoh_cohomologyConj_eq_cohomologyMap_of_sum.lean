-- Prove2me | solution 1 for GroundTheory.ProfCoh.cohomologyConj_eq_cohomologyMap_of_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:42:16.903394+00:00
-- url     : https://prove2.me/submissions/05679bfd-a18e-4575-ba91-9c456a8cb98c

import Mathlib
import Definitions.hex_bd.hex_ce.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_Descent
import Definitions.hex_b9.hex_68.Def_GroundTheory_ProfiniteCohomology_InflationRestriction
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_47.hex_fe.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_VanishingCore
import Theorems.hex_bc.hex_29.Thm_GroundTheory_ProfCoh_resTrivMor_hom_apply
import Theorems.hex_0f.hex_67.Thm_GroundTheory_ProfCoh_cohomologyMap_comp_cohomologyConj_of_apply
import Theorems.hex_55.hex_22.Thm_GroundTheory_GroupCoh_coe_restrictionInv_apply
import Theorems.hex_0a.hex_50.Thm_GroundTheory_ProfCoh_ClassFormation_invEquiv_apply
import Theorems.hex_6d.hex_43.Thm_GroundTheory_ProfCoh_QZDual_eval_apply
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_d2.hex_0f.Thm_GroundTheory_ProfCoh_coe_cohomologyResInv_apply
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_e7.hex_95.Thm_GroundTheory_ProfCoh_cohomologyMap_comp
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_12.hex_8b.Thm_GroundTheory_ProfCoh_resResHom_hom_apply
import Theorems.hex_ca.hex_dc.Thm_GroundTheory_ProfCoh_shapiroIso_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.coe_restrictionInv_apply
attribute [local simp] GroundTheory.ProfCoh.ClassFormation.invEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.QZDual.eval_apply
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.coe_cohomologyResInv_apply
attribute [local simp] GroundTheory.ProfCoh.cohomologyCoindCokernelIso_hom
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.resResHom_hom_apply
attribute [local simp] GroundTheory.ProfCoh.shapiroIso_hom


attribute [local simp] GroundTheory.ProfCoh.resTrivMor_hom_apply

set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (N : Subgroup G) [N.Normal]
namespace GroundTheory.ProfCoh
theorem _root_.solution {T A : Rep.{u} k G} [IsDiscreteRep T]
    [IsDiscreteRep A] (hT : ∀ (m : N) (t : T), T.ρ m t = t) (hA : ∀ (m : N) (a : A), A.ρ m a = a)
    {ι : Type} [Fintype ι] (i : ι → (T →ₗ[k] A)) (p : ι → (A →ₗ[k] T))
    (hip : ∑ j, i j ∘ₗ p j = LinearMap.id) (g : G) (hg : ∀ t : T, T.ρ g t = t) (n : ℕ)
    (hconj : cohomologyConj T N n g = 𝟙 _) :
    cohomologyConj A N n g = cohomologyMap (resTrivMor N hA hA (A.ρ g)) n := by
  have hipa : ∀ a : A, ∑ j, i j (p j a) = a := fun a => by
    have := congrArg (fun f : A →ₗ[k] A => f a) hip
    simpa [LinearMap.sum_apply] using this
  have hsum : ∑ j, resTrivMor N hA hT (p j) ≫ resTrivMor N hT hA (i j) = 𝟙 _ := by
    ext a
    rw [Rep.sum_hom, Representation.IntertwiningMap.toLinearMap_sum, LinearMap.sum_apply]
    exact hipa a
  have hsum' : ∑ j, resTrivMor N hA hT (p j) ≫ resTrivMor N hT hA (A.ρ g ∘ₗ i j) =
      resTrivMor N hA hA (A.ρ g) := by
    ext a
    rw [Rep.sum_hom, Representation.IntertwiningMap.toLinearMap_sum, LinearMap.sum_apply]
    change ∑ j, A.ρ g (i j (p j a)) = A.ρ g a
    rw [← map_sum, hipa]
  have hj : ∀ j, cohomologyMap (resTrivMor N hT hA (i j)) n ≫ cohomologyConj A N n g =
      cohomologyMap (resTrivMor N hT hA (A.ρ g ∘ₗ i j)) n := fun j => by
    rw [cohomologyMap_comp_cohomologyConj_of_apply N _ (resTrivMor N hT hA (A.ρ g ∘ₗ i j)) g
      (fun t => by rw [hg t]; rfl) n, hconj, Category.id_comp]
  calc cohomologyConj A N n g = 𝟙 _ ≫ cohomologyConj A N n g := (Category.id_comp _).symm
    _ = ∑ j, cohomologyMap (resTrivMor N hA hT (p j)) n ≫
          (cohomologyMap (resTrivMor N hT hA (i j)) n ≫ cohomologyConj A N n g) := by
        rw [← cohomologyMap_id, ← hsum, cohomologyMap_sum, Preadditive.sum_comp]
        simp only [cohomologyMap_comp, Category.assoc]
    _ = cohomologyMap (resTrivMor N hA hA (A.ρ g)) n := by
        simp only [hj, ← cohomologyMap_comp]
        rw [← cohomologyMap_sum, hsum']
end GroundTheory.ProfCoh
