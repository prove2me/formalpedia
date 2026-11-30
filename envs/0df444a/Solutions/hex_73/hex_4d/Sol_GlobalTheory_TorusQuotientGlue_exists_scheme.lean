-- Prove2me | solution 1 for GlobalTheory.TorusQuotientGlue.exists_scheme
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:43:31.558922+00:00
-- url     : https://prove2.me/submissions/9cc090c2-8a83-4288-a0ec-fa557373dbfe

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_b4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGroupQuotientPullback
import Definitions.hex_5a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceOfSection
import Definitions.hex_a7.hex_59.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsTorusQuotientSchemeOverNilpotentThickening
import Definitions.hex_e9.hex_14.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LocallyTrivialTorusQuotientFlatSurjectiveCosetsStatement
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_31.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSmoothTorusQuotientOfGoodOpenCover
import Theorems.hex_a4.hex_30.Thm_GlobalTheory_TorusQuotientGlue_exists_glue
import Theorems.hex_5a.hex_f9.Thm_GlobalTheory_Retract_appLE_comp_appLE
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_45.hex_2f.Thm_GlobalTheory_ThickGlue_exists_glue
import Theorems.hex_dd.hex_fc.Thm_GlobalTheory_ThickGlue_toSpec_naturality
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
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
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry Opposite
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.SS
noncomputable section
open GlobalTheory GlobalTheory.TorusQuotientGlue
open ThickGlue
set_option backward.isDefEq.respectTransparency false
namespace GlobalTheory.TorusQuotientGlue
theorem _root_.solution (Y : Scheme.{0}) (𝒰 : Set Y.Opens) (hc : ∀ x : Y, ∃ U : 𝒰, x ∈ U.1)
    (𝒜 : Y.Opensᵒᵖ ⥤ CommRingCat.{0}) (p : 𝒜 ⟶ Y.presheaf)
    (hbo : ∀ U ∈ 𝒰, ∀ a : 𝒜.obj (op U), Y.basicOpen ((p.app (op U)).hom a) ∈ 𝒰)
    (hbas : ∀ U ∈ 𝒰, ∀ V ∈ 𝒰, ∀ x : Y, x ∈ U → x ∈ V → ∃ a : 𝒜.obj (op U),
      x ∈ Y.basicOpen ((p.app (op U)).hom a) ∧ Y.basicOpen ((p.app (op U)).hom a) ≤ V)
    (hsu : ∀ U ∈ 𝒰, Surjective (toSpec p U))
    (hloc : ∀ U ∈ 𝒰, ∀ (a : 𝒜.obj (op U)) (W : Y.Opens) (_ : W = Y.basicOpen ((p.app (op U)).hom a)) (h : W ≤ U),
      IsOpenImmersion (Spec.map (𝒜.map (homOfLE h).op)))
    {S : Scheme.{0}} [IsAffine S] (g : Y ⟶ S) (β : ∀ U, Γ(S, ⊤) ⟶ 𝒜.obj (op U))
    (hβ : ∀ (U V : Y.Opens) (h : U ≤ V), β V ≫ 𝒜.map (homOfLE h).op = β U)
    (hβ' : ∀ U, β U ≫ p.app (op U) = g.appLE ⊤ U le_top) :
    ∃ (B : Scheme.{0}) (j : Y ⟶ B) (σ : B ⟶ S), j ≫ σ = g ∧ ∀ b : B, ∃ (V : B.Opens), b ∈ V ∧ IsAffineOpen V ∧
      j ⁻¹ᵁ V ∈ 𝒰 ∧ ∃ φ : Γ(B, V) ≅ 𝒜.obj (op (j ⁻¹ᵁ V)), φ.hom ≫ p.app _ = j.app V := by
  have hnat : ∀ {U V : Y.Opens} (h : U ≤ V) (x : Y) (hx : x ∈ U) (hx' : x ∈ V),
      Spec.map (𝒜.map (homOfLE h).op) (toSpec p U ⟨x, hx⟩) = toSpec p V ⟨x, hx'⟩ := fun {U V} h x hx hx' => by
    refine Eq.trans congr($(toSpec_naturality p h) ⟨x, hx⟩).symm ?_
    rw [Scheme.Hom.comp_apply]
    congr 1
    exact Subtype.ext (Scheme.homOfLE_apply _ _)
  have hfib : ∀ (V : Y.Opens) (a : 𝒜.obj (op V)) (x : V.toScheme),
      x.1 ∈ Y.basicOpen ((p.app (op V)).hom a) ↔ toSpec p V x ∈ PrimeSpectrum.basicOpen a := fun V a x =>
    (SetLike.ext_iff.1 (Scheme.Opens.toSpecΓ_preimage_basicOpen V ((p.app (op V)).hom a)) x).symm
  have hres : ∀ {U V : Y.Opens} (h : U ≤ V) (a : 𝒜.obj (op V)), Y.basicOpen ((p.app (op V)).hom a) ≤ U →
      Y.basicOpen ((p.app (op V)).hom a) = Y.basicOpen ((p.app (op U)).hom ((𝒜.map (homOfLE h).op).hom a)) :=
    fun {U V} h a hf => by
      have := congr($(p.naturality (homOfLE h).op).hom a)
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
      rw [this, Scheme.basicOpen_res]
      exact (inf_eq_right.mpr hf).symm
  have hopen : ∀ U ∈ 𝒰, ∀ V ∈ 𝒰, ∀ h : U ≤ V,
      IsOpenImmersion (Spec.map (𝒜.map (homOfLE h).op)) := by
    intro U hU V hV h
    have := hsu U hU
    apply IsOpenImmersion.of_forall_source_exists
    · intro x y hxy
      obtain ⟨⟨x, hx⟩, rfl⟩ := (toSpec p U).surjective x
      obtain ⟨⟨y, hy⟩, rfl⟩ := (toSpec p U).surjective y
      rw [hnat h x hx (h hx), hnat h y hy (h hy)] at hxy
      obtain ⟨a, hxa, ha⟩ := hbas V hV U hU x (h hx) hx
      have hya : y ∈ Y.basicOpen ((p.app (op V)).hom a) :=
        (hfib V a ⟨y, h hy⟩).2 (hxy ▸ (hfib V a ⟨x, h hx⟩).1 hxa)
      have := hloc V hV a _ rfl (ha.trans h)
      rw [← hnat (ha.trans h) x hxa, ← hnat (ha.trans h) y hya] at hxy
      rw [← hnat ha x hxa, ← hnat ha y hya, (Spec.map _).isOpenEmbedding.injective hxy]
    · intro x
      obtain ⟨⟨x, hx⟩, rfl⟩ := (toSpec p U).surjective x
      obtain ⟨a, hxa, ha⟩ := hbas V hV U hU x (h hx) hx
      refine ⟨_, _, hloc U hU _ _ (hres h a ha) ha, ⟨toSpec p _ ⟨x, hxa⟩, hnat _ _ _ _⟩, ?_⟩
      rw [← Spec.map_comp, ← 𝒜.map_comp]
      exact hloc V hV a _ rfl (ha.trans h)
  obtain ⟨B, j, σ, κ, hκ, h0, h1, h2, h3⟩ := exists_glue Y 𝒰
    (fun U hU V hV x hxU hxV ↦ by
      obtain ⟨a, hxa, ha⟩ := hbas U hU V hV x hxU hxV
      exact ⟨_, hbo U hU a, hxa, Y.basicOpen_le _, ha⟩) hc (specDiagram 𝒰 𝒜)
    (fun {U V} f ↦ hopen _ U.2 _ V.2 f.le) (fun U ↦ toSpec p U.1)
    (fun U ↦ hsu _ U.2) (fun h ↦ toSpec_naturality p h)
    (fun {U V} f x z hz => by
      have := hsu _ U.2
      obtain ⟨⟨y, hy⟩, rfl⟩ := (toSpec p U.1).surjective z
      have e := (hnat f.le y hy (f.le hy)).symm.trans hz
      obtain ⟨a, hya, ha⟩ := hbas _ V.2 _ U.2 y (f.le hy) hy
      exact ha ((hfib _ a x).2 (e ▸ (hfib _ a ⟨y, f.le hy⟩).1 hya)))
    g (fun U => Spec.map (β U.1) ≫ (isAffineOpen_top S).fromSpec)
    (fun {U V} f => by
      change Spec.map _ ≫ _ = _
      rw [← Spec.map_comp_assoc, hβ])
    (fun U => by
      rw [toSpec, Category.assoc, ← Spec.map_comp_assoc, hβ', Scheme.Opens.toSpecΓ_SpecMap_appLE_assoc,
        IsAffineOpen.toSpecΓ_fromSpec, Scheme.Hom.resLE_comp_ι])
  refine ⟨B, j, σ, h0, fun b => ?_⟩
  obtain ⟨⟨U, h⟩, hb⟩ := h3 b
  have : IsAffine ((specDiagram 𝒰 𝒜).obj ⟨U, h⟩) := inferInstanceAs (IsAffine (Spec _))
  have hU : j ⁻¹ᵁ (κ ⟨U, h⟩).opensRange = U := h2 ⟨U, h⟩
  refine ⟨_, hb, isAffineOpen_opensRange _, hU.symm ▸ h, ?_⟩
  generalize hV : (κ ⟨U, h⟩).opensRange = V at hU
  subst hU
  have hle : ⊤ ≤ (κ ⟨_, h⟩) ⁻¹ᵁ V := by
    intro x _
    have : κ ⟨_, h⟩ x ∈ (κ ⟨_, h⟩).opensRange := ⟨x, rfl⟩
    rwa [hV] at this
  have hiso : IsIso ((κ ⟨_, h⟩).appLE V ⊤ hle) := by
    have := (κ ⟨_, h⟩).isIso_app V hV.ge
    have : IsIso (homOfLE hle) := homOfLE_isIso_of_eq _ (top_le_iff.mp hle).symm
    rw [Scheme.Hom.appLE]
    infer_instance
  refine ⟨asIso ((κ ⟨_, h⟩).appLE V ⊤ hle) ≪≫ Scheme.ΓSpecIso _, ?_⟩
  have e1 : (j ⁻¹ᵁ V).ι ≫ j = (j ⁻¹ᵁ V).toSpecΓ ≫ Spec.map (p.app _) ≫ κ ⟨_, h⟩ := by
    simpa [toSpec] using h1 ⟨_, h⟩
  have hle' : ⊤ ≤ ((j ⁻¹ᵁ V).ι ≫ j) ⁻¹ᵁ V := fun x _ ↦ x.2
  have e2 : ((j ⁻¹ᵁ V).ι ≫ j).appLE V ⊤ hle' =
    ((j ⁻¹ᵁ V).toSpecΓ ≫ Spec.map (p.app _) ≫ κ ⟨_, h⟩).appLE V ⊤ (e1 ▸ hle') := by
    congr 1
  rw [← cancel_mono (j ⁻¹ᵁ V).topIso.inv]
  simp only [Iso.trans_hom, asIso_hom, Category.assoc]
  rw [← Scheme.ΓSpecIso_naturality_assoc, ← Scheme.Opens.toSpecΓ_appTop]
  refine Eq.trans ?_ (e2.symm.trans ?_)
  · simp only [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    rw [← Category.assoc, Scheme.Hom.appLE_comp_appLE]
    exact Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _
  · rw [← Scheme.Hom.appLE_comp_appLE (j ⁻¹ᵁ V).ι j V (j ⁻¹ᵁ V) ⊤ le_rfl (fun x _ ↦ x.2),
      ← Scheme.Hom.app_eq_appLE]
    congr 1
    simp only [Scheme.Opens.topIso_inv, Scheme.Opens.ι_appLE]
    congr 1
end GlobalTheory.TorusQuotientGlue
