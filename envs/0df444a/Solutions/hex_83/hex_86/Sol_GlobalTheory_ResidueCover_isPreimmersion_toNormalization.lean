-- Prove2me | solution 1 for GlobalTheory.ResidueCover.isPreimmersion_toNormalization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:07:09.147619+00:00
-- url     : https://prove2.me/submissions/786a41d5-1441-4b74-b695-a71d728eade6

import Mathlib
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GenericExistsUniqueOActOfIsGrpPullback
import Definitions.hex_b1.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIntegralClosureOfEssFiniteTypeField
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_1b.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteNormalCoverResiduePoint
import Theorems.hex_2c.hex_86.Thm_GlobalTheory_ResidueCover_exists_integral_multiple
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ResidueCover
namespace GlobalTheory.ResidueCover
theorem _root_.solution {Z : Scheme.{0}} (z₀ : Z) {K : Type} [Field K]
    [Algebra (Z.residueField z₀) K] [Algebra.IsAlgebraic (Z.residueField z₀) K]
    (g : Spec (CommRingCat.of K) ⟶ Z) [QuasiCompact g] [QuasiSeparated g]
    (hg : g = Spec.map (Z.residue z₀ ≫ CommRingCat.ofHom (algebraMap (Z.residueField z₀) K)) ≫
      Z.fromSpecStalk z₀) : IsPreimmersion g.toNormalization := by
  set cp : Spec (CommRingCat.of K) := IsLocalRing.closedPoint K with hcp
  set j := g.toNormalization with hj
  set π := g.fromNormalization with hπ
  have hjπ : j ≫ π = g := g.toNormalization_fromNormalization
  haveI hloc : IsLocalHom
      (Z.residue z₀ ≫ CommRingCat.ofHom (algebraMap (Z.residueField z₀) K)).hom := by
    refine ⟨fun a ha => ?_⟩
    by_contra hn
    have h : (Z.residue z₀).hom a = 0 := (IsLocalRing.residue_eq_zero_iff a).mpr hn
    exact ha.ne_zero ((congrArg (algebraMap (Z.residueField z₀) K) h).trans (map_zero _))
  have hgcp : g cp = z₀ := by
    rw [hg, Scheme.Hom.comp_apply, hcp]
    erw [Spec_closedPoint]
    exact Scheme.fromSpecStalk_closedPoint
  let φ := Scheme.stalkClosedPointTo (R := CommRingCat.of K) j
  have hsurj : Function.Surjective φ.hom := by
    intro k
    obtain ⟨_, ⟨U, hU, rfl⟩, hηU, -⟩ :=
      Z.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z₀) isOpen_univ
    letI : Algebra Γ(Z, U) (Z.residueField z₀) := (Z.evaluation U z₀ hηU).hom.toAlgebra
    letI : Algebra Γ(Z, U) K :=
      ((algebraMap (Z.residueField z₀) K).comp (algebraMap Γ(Z, U) (Z.residueField z₀))).toAlgebra
    haveI : IsScalarTower Γ(Z, U) (Z.residueField z₀) K := .of_algebraMap_eq' rfl
    have hfrac : ∀ z : Z.residueField z₀, ∃ a b : Γ(Z, U),
        z = algebraMap _ _ a / algebraMap _ _ b := by
      intro z
      obtain ⟨s, rfl⟩ := Z.residue_surjective z₀ z
      letI := Z.presheaf.algebra_section_stalk (⟨z₀, hηU⟩ : U)
      haveI := hU.isLocalization_stalk ⟨z₀, hηU⟩
      obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (hU.primeIdealOf ⟨z₀, hηU⟩).asIdeal.primeCompl
        (S := Z.presheaf.stalk z₀) s
      have hu := (IsLocalization.map_units (Z.presheaf.stalk z₀) b).map (Z.residue z₀).hom
      refine ⟨a, b, ?_⟩
      have := congrArg (Z.residue z₀).hom hab
      rw [map_mul] at this
      exact (eq_div_iff hu.ne_zero).mpr this
    obtain ⟨y, hy0, hc⟩ := exists_integral_multiple Γ(Z, U) (Z.residueField z₀) K hfrac k
    have hcU : g cp ∈ U := hgcp ▸ hηU
    letI : Algebra Γ(Z, U) Γ(Spec (CommRingCat.of K), g ⁻¹ᵁ U) := (g.app U).hom.toAlgebra
    let ρ : Γ(Spec (CommRingCat.of K), g ⁻¹ᵁ U) →+* K :=
      ((Spec (CommRingCat.of K)).presheaf.germ (g ⁻¹ᵁ U) cp hcU ≫
        (stalkClosedPointIso (CommRingCat.of K)).hom).hom
    have hρA : ∀ a : Γ(Z, U), ρ (algebraMap _ _ a) = algebraMap Γ(Z, U) K a := by
      intro a
      have key : ∀ (g' : Spec (CommRingCat.of K) ⟶ Z) (hg' : g' = Spec.map (Z.residue z₀ ≫
          CommRingCat.ofHom (algebraMap (Z.residueField z₀) K)) ≫ Z.fromSpecStalk z₀)
          (hU' : g' (IsLocalRing.closedPoint K) ∈ U),
          (stalkClosedPointIso (CommRingCat.of K)).hom
            ((Spec (CommRingCat.of K)).presheaf.germ (g' ⁻¹ᵁ U) (IsLocalRing.closedPoint K) hU'
              (g'.app U a)) = algebraMap Γ(Z, U) K a := by
        intro g' hg' hU'
        subst hg'
        have e := Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk
          (Z.residue z₀ ≫ CommRingCat.ofHom (algebraMap (Z.residueField z₀) K)) U hU'
        refine Eq.trans ?_ (congrArg (fun q => q.hom a) e)
        change _ = (stalkClosedPointIso (CommRingCat.of K)).hom.hom ((Scheme.Hom.stalkMap _ _).hom
          ((Z.presheaf.germ U _ hU').hom a))
        congr 1
        exact (Scheme.Hom.germ_stalkMap_apply _ _ _ _ _).symm
      exact key g hg hcU
    have htop : g ⁻¹ᵁ U = ⊤ := Scheme.preimage_eq_top_of_closedPoint_mem g hcU
    let res := (Spec (CommRingCat.of K)).presheaf.map (homOfLE (le_top : g ⁻¹ᵁ U ≤ ⊤)).op
    have hres : Function.Bijective res.hom := by
      have : IsIso res := by
        have e : homOfLE (le_top : g ⁻¹ᵁ U ≤ ⊤) = eqToHom htop := Subsingleton.elim _ _
        simp only [res, e]; infer_instance
      exact ConcreteCategory.bijective_of_isIso res
    have hρres : ∀ t, ρ (res.hom t) = (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom t := by
      intro t
      change (stalkClosedPointIso _).hom.hom (((Spec _).presheaf.germ _ cp hcU).hom (res.hom t)) = _
      refine (congrArg (stalkClosedPointIso (CommRingCat.of K)).hom.hom
        (TopCat.Presheaf.germ_res_apply (Spec (CommRingCat.of K)).presheaf
          (homOfLE (le_top : g ⁻¹ᵁ U ≤ ⊤)) cp hcU t)).trans ?_
      exact congrArg (fun q => q.hom t) (germ_stalkClosedPointIso_hom (CommRingCat.of K))
    have hρ : Function.Bijective ρ := by
      have hb : Function.Bijective (ρ ∘ res.hom) := by
        rw [show ρ ∘ res.hom = (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom from funext hρres]
        exact ConcreteCategory.bijective_of_isIso _
      exact (Function.Bijective.of_comp_iff ρ hres).mp hb
    let ρA : Γ(Spec (CommRingCat.of K), g ⁻¹ᵁ U) →ₐ[Γ(Z, U)] K := { ρ with commutes' := hρA }
    obtain ⟨r, hr⟩ := hρ.2 (y • k)
    have hrint : IsIntegral Γ(Z, U) r :=
      (isIntegral_algHom_iff ρA hρ.1).mp (by rw [show ρA r = y • k from hr]; exact hc)
    have hξU : j cp ∈ π ⁻¹ᵁ U := by
      change π (j cp) ∈ U
      rw [← Scheme.Hom.comp_apply, hjπ]
      exact hcU
    have hval : ∀ (r : Γ(Spec (CommRingCat.of K), g ⁻¹ᵁ U)) (hr : IsIntegral Γ(Z, U) r),
        φ.hom (g.normalization.presheaf.germ (π ⁻¹ᵁ U) _ hξU
          ((g.normalizationObjIso hU).inv.hom ⟨r, hr⟩)) = ρ r := by
      intro r hr
      set b : Γ(g.normalization, π ⁻¹ᵁ U) := (g.normalizationObjIso hU).inv.hom ⟨r, hr⟩ with hb
      have hφ : φ.hom (g.normalization.presheaf.germ (π ⁻¹ᵁ U) _ hξU b) =
          (stalkClosedPointIso (CommRingCat.of K)).hom
            ((Spec (CommRingCat.of K)).presheaf.germ (j ⁻¹ᵁ π ⁻¹ᵁ U) cp hξU (j.app _ b)) := by
        change (stalkClosedPointIso (CommRingCat.of K)).hom.hom ((Scheme.Hom.stalkMap j cp).hom _) = _
        congr 1
        exact Scheme.Hom.germ_stalkMap_apply _ _ _ _ _
      refine hφ.trans ?_
      have hv : ((g.normalizationObjIso hU).hom ≫
          CommRingCat.ofHom (Subalgebra.val _).toRingHom).hom b = r := by
        change ((g.normalizationObjIso hU).hom.hom ((g.normalizationObjIso hU).inv.hom ⟨r, hr⟩)).1 = r
        rw [Iso.inv_hom_id_apply]
      rw [g.normalizationObjIso_hom_val hU, Scheme.Hom.appLE] at hv
      rw [← hv]
      change _ = (stalkClosedPointIso _).hom.hom (((Spec _).presheaf.germ _ cp hcU).hom
        (((Spec _).presheaf.map _).hom ((g.toNormalization.app _).hom b)))
      exact congrArg (stalkClosedPointIso (CommRingCat.of K)).hom.hom
        (TopCat.Presheaf.germ_res_apply (Spec (CommRingCat.of K)).presheaf _ cp hcU _).symm
    have h1 := (hval r hrint).trans hr
    have h2 := (hval (algebraMap _ _ y) isIntegral_algebraMap).trans (hρA y)
    have hu : IsUnit (g.normalization.presheaf.germ (π ⁻¹ᵁ U) _ hξU
        ((g.normalizationObjIso hU).inv.hom ⟨algebraMap _ _ y, isIntegral_algebraMap⟩)) :=
      IsLocalHom.map_nonunit (f := φ.hom) _ (by rw [h2]; exact hy0.isUnit)
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    have h3 := congrArg φ.hom hv
    rw [map_mul, map_one, h2] at h3
    refine ⟨g.normalization.presheaf.germ (π ⁻¹ᵁ U) _ hξU
      ((g.normalizationObjIso hU).inv.hom ⟨r, hrint⟩) * v, ?_⟩
    rw [map_mul, h1, Algebra.smul_def, mul_right_comm]
    exact (congrArg (· * k) h3).trans (one_mul k)
  refine { stalkMap_surjective := fun x => ?_, isEmbedding := .of_subsingleton _ }
  obtain rfl : x = cp := Subsingleton.elim _ _
  exact Function.Surjective.of_comp_left (f := (stalkClosedPointIso (CommRingCat.of K)).hom.hom)
    hsurj (ConcreteCategory.bijective_of_isIso (stalkClosedPointIso (CommRingCat.of K)).hom).1
end GlobalTheory.ResidueCover
