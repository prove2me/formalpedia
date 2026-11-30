-- Prove2me | solution 1 for GlobalTheory.ZH.RatModel.isAffineOpen_of_isHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:00:21.241295+00:00
-- url     : https://prove2.me/submissions/e55b4457-238c-4022-95d9-34dca118b3b8

import Mathlib
import Definitions.hex_7a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomExtOfIsOpenImmersion
import Definitions.hex_b3.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAffineOpenRingOnEqAdjoinInv
import Definitions.hex_bf.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsHomRangeSubset
import Theorems.hex_f9.hex_81.Thm_GlobalTheory_ZH_RatModel_exists_hom_range_subset
import Theorems.hex_58.hex_d8.Thm_GlobalTheory_ZH_RatModel_IsHom_map_mem_O
import Theorems.hex_27.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_unique
import Theorems.hex_dd.hex_5f.Thm_GlobalTheory_ZH_RatModel_hom_ext_of_isOpenImmersion
import Theorems.hex_8c.hex_cf.Thm_GlobalTheory_ZH_RatModel_isHom_id
import Theorems.hex_74.hex_15.Thm_GlobalTheory_ZH_RatModel_mem_ringOn_univ_ofAffine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.RatModel
open GlobalTheory.Points
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : RatModel o Ω}
  {Ω' : Type} [Field Ω'] [Algebra o Ω'] {M' : RatModel o Ω'} {φ : Ω →ₐ[o] Ω'}
namespace GlobalTheory.ZH.RatModel
theorem _root_.solution (R : Subalgebra o Ω) [Algebra.FiniteType o R] [IsFractionRing R Ω] {U : M.Z.Opens}
    (hR : R ≤ M.ringOn U) {g : (ofAffine o Ω R).Z ⟶ M.Z} (hg : M.IsHom (ofAffine o Ω R) (AlgHom.id o Ω) g)
    (hU : Set.range g ⊆ U) : IsAffineOpen U ∧ M.ringOn U = R := by
  have hne : (U : Set M.Z).Nonempty := ⟨_, hU ⟨genericPoint _, rfl⟩⟩
  refine ⟨?_, le_antisymm (fun x hx => ?_) hR⟩
  · haveI : IsAffine (ofAffine o Ω R).Z := inferInstanceAs (IsAffine (Sp R))
    obtain ⟨p, h, hp, -, e⟩ := exists_hom_range_subset (M := ofAffine o Ω R) (φ := AlgHom.id o Ω)
      (isAffineOpen_top _) ⟨genericPoint _, trivial⟩ hne fun x hx => by
        obtain ⟨a, rfl⟩ := mem_ringOn_univ_ofAffine.1 hx
        exact hR a.2
    have hid : spMap (AlgHom.id o Ω).toRingHom = 𝟙 _ := Spec.map_id _
    have hg' : (ofAffine o Ω R).pt ≫ g = M.pt := by
      have := hg
      rwa [IsHom, hid, Category.id_comp] at this
    have e1 : h ≫ g = U.ι := hom_ext_of_isOpenImmersion (φ := AlgHom.id o Ω) U.ι hp
      (by rw [← Category.assoc, e, Category.assoc, hg']) (by rw [hp, hid, Category.id_comp])
    have hr : Set.range g ⊆ Set.range U.ι := by rwa [Scheme.Opens.range_ι]
    have hl := IsOpenImmersion.lift_fac U.ι g hr
    set l := IsOpenImmersion.lift U.ι g hr
    have e2 : h ≫ l = 𝟙 _ := by rw [← cancel_mono U.ι, Category.assoc, hl, e1, Category.id_comp]
    have e3 : l ≫ h = 𝟙 _ := by
      refine IsHom.unique (φ := AlgHom.id o Ω) ?_ (isHom_id _)
      have : (ofAffine o Ω R).pt ≫ l = p := by rw [← cancel_mono U.ι, Category.assoc, hl, hg', hp]
      rw [IsHom, ← Category.assoc, this, e]
    haveI : IsIso h := ⟨l, e2, e3⟩
    exact IsAffine.of_isIso h
  · obtain ⟨a, rfl⟩ := mem_ringOn_univ_ofAffine.1 (mem_ringOn.2 fun z _ =>
      hg.map_mem_O (mem_ringOn.1 hx (g z) (hU ⟨z, rfl⟩)))
    exact a.2
end GlobalTheory.ZH.RatModel
