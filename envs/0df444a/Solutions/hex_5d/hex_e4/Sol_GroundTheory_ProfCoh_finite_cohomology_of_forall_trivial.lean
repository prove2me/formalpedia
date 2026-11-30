-- Prove2me | solution 1 for GroundTheory.ProfCoh.finite_cohomology_of_forall_trivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:36:41.261028+00:00
-- url     : https://prove2.me/submissions/e16fa5af-2c50-42e8-97dd-ea5bcee09e0f

import Mathlib
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_68.hex_eb.Def_GroundTheory_ProfiniteCohomology_EulerChar
import Definitions.hex_66.hex_79.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_AdditiveSnake
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
import Definitions.hex_a7.hex_8a.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_Devissage
import Theorems.hex_13.hex_af.Thm_P2M_GroundTheory_ProfCoh_finite_cohomology_X__succ_4fc36ea9c7cd
import Theorems.hex_e7.hex_79.Thm_GroundTheory_ProfCoh_cokerShortComplex_shortExact
import Theorems.hex_03.hex_88.Thm_GroundTheory_ProfCoh_finite_cohomology_zero
import Theorems.hex_5a.hex_b5.Thm_GroundTheory_ProfCoh_exists_openSubgroup_le_fixing
import Theorems.hex_0a.hex_50.Thm_GroundTheory_ProfCoh_ClassFormation_invEquiv_apply
import Theorems.hex_6d.hex_43.Thm_GroundTheory_ProfCoh_QZDual_eval_apply
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_8e.hex_a0.Thm_GroundTheory_ProfCoh_coe_torsNRep_apply
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_ad.hex_3b.Thm_GroundTheory_ProfCoh_modNRep_mk
import Theorems.hex_12.hex_8b.Thm_GroundTheory_ProfCoh_resResHom_hom_apply
import Theorems.hex_ca.hex_dc.Thm_GroundTheory_ProfCoh_shapiroIso_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.ProfCoh.ClassFormation.invEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.QZDual.eval_apply
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.coe_torsNRep_apply
attribute [local simp] GroundTheory.ProfCoh.cohomologyCoindCokernelIso_hom
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.modNRep_mk
attribute [local simp] GroundTheory.ProfCoh.resResHom_hom_apply
attribute [local simp] GroundTheory.ProfCoh.shapiroIso_hom



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
attribute [local instance 2000] Rep.hV2
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
namespace GroundTheory.ProfCoh
theorem _root_.solution [CompactSpace G] (n R : ℕ) (W₀ : OpenSubgroup G)
    (h : ∀ V : OpenSubgroup G, V ≤ W₀ → ∀ (A : Rep.{u} (ULift.{u} ℤ) (V : Subgroup G))
      [IsDiscreteRep A] [Finite A], (∀ (g : (V : Subgroup G)) (a : A), A.ρ g a = a) →
        (∀ a : A, n • a = 0) → ∀ r ≤ R, Finite (cohomology A r))
    (U : OpenSubgroup G) (M : Rep.{u} (ULift.{u} ℤ) (U : Subgroup G)) [IsDiscreteRep M] [Finite M]
    (hM : ∀ m : M, n • m = 0) : ∀ r ≤ R, Finite (cohomology M r) := by
  intro r
  induction r generalizing M with
  | zero => exact fun _ => finite_cohomology_zero M
  | succ r ih =>
    intro hr
    obtain ⟨V, hVU, hVW, hfix⟩ := exists_openSubgroup_le_fixing U W₀ M
    let V' : OpenSubgroup (U : Subgroup G) :=
      { toSubgroup := (V : Subgroup G).subgroupOf U
        isOpen' := V.isOpen.preimage continuous_subtype_val }
    let B : Rep.{u} (ULift.{u} ℤ) ((V : Subgroup G).subgroupOf U) :=
      Rep.res ((V' : Subgroup (U : Subgroup G))).subtype M
    let i := coindUnit (V' : Subgroup (U : Subgroup G)) M
    have hi : Function.Injective i.hom := by
      intro a b hab
      have h1 := congrArg (fun f : Rep.coind (V' : Subgroup (U : Subgroup G)).subtype B => f.1 1) hab
      simp only [i] at h1
      rw [coindUnit_hom_apply, coindUnit_hom_apply] at h1
      simpa using h1
    have hS := cokerShortComplex_shortExact i hi
    have : IsDiscreteRep B := isDiscreteRep_res_subtype M _
    have : IsDiscreteRep (cokerShortComplex i).X₁ := (inferInstance : IsDiscreteRep M)
    have : CompactSpace (U : Subgroup G) := compactSpace_openSubgroup U
    have hN2 : IsDiscreteRep (Rep.coind (V' : Subgroup (U : Subgroup G)).subtype
        (Rep.res (V' : Subgroup (U : Subgroup G)).subtype M)) :=
      @isDiscreteRep_coind (ULift.{u} ℤ) (U : Subgroup G) _ _ _ _ V' B (isDiscreteRep_res_subtype M _) _
    have : IsDiscreteRep (cokerShortComplex i).X₂ := hN2
    have : IsDiscreteRep (cokerShortComplex i).X₃ := isDiscreteRep_quotient _ _ _
    have : Finite B := inferInstanceAs (Finite M)
    have : Finite (cokerShortComplex i).X₂ :=
      finite_coind (k := ULift.{u} ℤ) (G := (U : Subgroup G)) V' B
    have : Finite (cokerShortComplex i).X₃ :=
      Finite.of_surjective (cokerShortComplex i).g.hom
        ((Rep.epi_iff_surjective _).1 hS.epi_g)
    have hNn : ∀ b : (cokerShortComplex i).X₂, n • b = 0 := by
      intro b
      apply Subtype.ext
      funext x
      exact hM (b.1 x)
    have hQ : ∀ q : (cokerShortComplex i).X₃, n • q = 0 := by
      intro q
      obtain ⟨b, rfl⟩ := (Rep.epi_iff_surjective _).1 hS.epi_g q
      rw [← map_nsmul, hNn b, map_zero]
    have : Finite (cohomology (cokerShortComplex i).X₃ r) := ih _ hQ (by omega)
    have : Finite (cohomology (cokerShortComplex i).X₂ (r + 1)) := by
      have : IsDiscreteRep (subgroupOfTransport hVU B) := isDiscreteRep_subgroupOfTransport hVU B
      have : Finite (cohomology (subgroupOfTransport hVU B) (r + 1)) :=
        h V hVW (subgroupOfTransport hVU B) (fun g a => hfix _ a) (fun a => hM a) (r + 1) hr
      exact Finite.of_equiv _
        (cohomologySubgroupOfIso hVU B (r + 1) ≪≫
          (shapiroIso V' B (r + 1)).symm).toLinearEquiv.toEquiv
    exact finite_cohomology_X₁_succ hS r
end GroundTheory.ProfCoh
