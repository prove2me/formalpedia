-- Prove2me | solution 1 for GlobalTheory.TorusQuotientGlue.exists_glue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:15:00.929413+00:00
-- url     : https://prove2.me/submissions/a02dd6b7-1a23-4646-a682-8270c30637db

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
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_92.hex_d8.Thm_GlobalTheory_UU_TorusCompat_of_comp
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
set_option backward.isDefEq.respectTransparency false
namespace GlobalTheory.TorusQuotientGlue
theorem _root_.solution (Y : Scheme.{0}) (𝒰 : Set Y.Opens)
    (hbas : ∀ U ∈ 𝒰, ∀ V ∈ 𝒰, ∀ x : Y, x ∈ U → x ∈ V → ∃ W ∈ 𝒰, x ∈ W ∧ W ≤ U ∧ W ≤ V)
    (hc : ∀ x : Y, ∃ U : 𝒰, x ∈ U.1) (F : 𝒰 ⥤ Scheme.{0})
    (hF : ∀ {U V : 𝒰} (f : U ⟶ V), IsOpenImmersion (F.map f))
    (e : ∀ U : 𝒰, U.1.toScheme ⟶ F.obj U) (hs : ∀ U, Surjective (e U))
    (hnat : ∀ {U V : 𝒰} (h : U.1 ≤ V.1),
      Y.homOfLE h ≫ e V = e U ≫ F.map (homOfLE (show U ≤ V from h)))
    (hsat : ∀ {U V : 𝒰} (f : U ⟶ V) (x : V.1.toScheme) (z : F.obj U), F.map f z = e V x → x.1 ∈ U.1)
    {S : Scheme.{0}} (g : Y ⟶ S) (s : ∀ U, F.obj U ⟶ S) (hs₁ : ∀ {U V : 𝒰} (f : U ⟶ V), F.map f ≫ s V = s U)
    (hs₂ : ∀ U, e U ≫ s U = U.1.ι ≫ g) :
    ∃ (B : Scheme.{0}) (j : Y ⟶ B) (σ : B ⟶ S) (κ : ∀ U, F.obj U ⟶ B) (_ : ∀ U, IsOpenImmersion (κ U)),
      j ≫ σ = g ∧ (∀ U, U.1.ι ≫ j = e U ≫ κ U) ∧ (∀ U, j ⁻¹ᵁ (κ U).opensRange = U.1) ∧
      ∀ b : B, ∃ U, b ∈ (κ U).opensRange := by
  have hnat' : ∀ {U V : 𝒰} (f : U ⟶ V) (x : U.1.toScheme),
      F.map f (e U x) = e V (Y.homOfLE (show U.1 ≤ V.1 from f.le) x) := by
    intro U V f x
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hnat]
    rfl
  have hnat'' : ∀ {U V : 𝒰} (f : U ⟶ V) (x : Y) (h : x ∈ U.1) (h' : x ∈ V.1),
      F.map f (e U ⟨x, h⟩) = e V ⟨x, h'⟩ := by
    intro U V f x h h'
    rw [hnat']; congr 1; apply Subtype.ext; simp
  have : (F ⋙ Scheme.forget).IsLocallyDirected := by
    constructor
    intro U V W f g x y h
    obtain ⟨⟨x, hx⟩, rfl⟩ := (e U).surjective x
    have h' : F.map f (e U ⟨x, hx⟩) = F.map g y := h
    rw [hnat'' f x hx (f.le hx)] at h'
    have hxV : x ∈ V.1 := hsat g _ y h'.symm
    obtain ⟨T, hT, hxT, h1, h2⟩ := hbas U.1 U.2 V.1 V.2 x hx hxV
    refine ⟨⟨T, hT⟩, homOfLE h1, homOfLE h2, e ⟨T, hT⟩ ⟨x, hxT⟩, hnat'' _ x hxT hx, ?_⟩
    refine (hnat'' (homOfLE (show (⟨T, hT⟩ : 𝒰) ≤ V from h2)) x hxT hxV).trans ?_
    exact (F.map g).isOpenEmbedding.injective ((hnat'' g x hxV _).trans h')
  have key2 : ∀ {U V : 𝒰} (x : U.1.toScheme) (y : F.obj V),
      colimit.ι F U (e U x) = colimit.ι F V y → x.1 ∈ V.1 := by
    intro U V x y h
    obtain ⟨W, f, g, z, h1, h2⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff F).mp h
    exact g.le (hsat f x z h1)
  have hcov : TopologicalSpace.IsOpenCover (fun U : 𝒰 ↦ U.1) :=
    eq_top_iff.2 fun x _ => TopologicalSpace.Opens.mem_iSup.2 (hc x)
  let 𝒱 : Y.OpenCover := Y.openCoverOfIsOpenCover (fun U : 𝒰 ↦ U.1) hcov
  let j : Y ⟶ colimit F := 𝒱.glueMorphisms (fun U ↦ e U ≫ colimit.ι F U) (by
    intro U V
    apply Scheme.hom_ext_of_forall
    intro x
    have hx : (pullback.fst (𝒱.f U) (𝒱.f V) x).1 = (pullback.snd (𝒱.f U) (𝒱.f V) x).1 :=
      congr($(pullback.condition (f := 𝒱.f U) (g := 𝒱.f V)) x)
    obtain ⟨W, hW, hxW, h1, h2⟩ := hbas U.1 U.2 V.1 V.2 _ (pullback.fst (𝒱.f U) (𝒱.f V) x).2
      (hx ▸ (pullback.snd (𝒱.f U) (𝒱.f V) x).2)
    let α : W.toScheme ⟶ pullback (𝒱.f U) (𝒱.f V) :=
      pullback.lift (Y.homOfLE h1) (Y.homOfLE h2) ((Y.homOfLE_ι h1).trans (Y.homOfLE_ι h2).symm)
    have hα1 : α ≫ pullback.fst _ _ = Y.homOfLE h1 := pullback.lift_fst _ _ _
    have hα2 : α ≫ pullback.snd _ _ = Y.homOfLE h2 := pullback.lift_snd _ _ _
    have : IsOpenImmersion (α ≫ pullback.fst _ _) := by rw [hα1]; infer_instance
    have : IsOpenImmersion α := .of_comp _ (pullback.fst _ _)
    refine ⟨α.opensRange, ⟨⟨_, hxW⟩, ?_⟩, ?_⟩
    · apply (pullback.fst (𝒱.f U) (𝒱.f V)).isOpenEmbedding.injective
      rw [← Scheme.Hom.comp_apply, hα1]
      exact Subtype.ext (Scheme.homOfLE_apply _ _)
    · rw [← cancel_epi α.isoOpensRange.hom]
      simp only [Scheme.Hom.isoOpensRange_hom_ι_assoc]
      rw [reassoc_of% hα1, reassoc_of% hα2, reassoc_of% (hnat (U := ⟨W, hW⟩) (V := U) h1),
        reassoc_of% (hnat (U := ⟨W, hW⟩) (V := V) h2), colimit.w, colimit.w])
  have hj : ∀ U : 𝒰, U.1.ι ≫ j = e U ≫ colimit.ι F U := fun U ↦ 𝒱.ι_glueMorphisms _ _ U
  have hj' : ∀ (U : 𝒰) (x : U.1.toScheme), j x.1 = colimit.ι F U (e U x) := fun U x ↦
    congr($(hj U) x)
  let c : Cocone F := ⟨S, ⟨s, fun U V f => (hs₁ f).trans (Category.comp_id _).symm⟩⟩
  refine ⟨colimit F, j, colimit.desc F c, colimit.ι F, inferInstance, ?_, hj, fun U => ?_, fun b => ?_⟩
  · refine 𝒱.hom_ext _ _ fun U => ?_
    change U.1.ι ≫ _ = U.1.ι ≫ _
    rw [reassoc_of% (hj U), colimit.ι_desc, hs₂]
  · ext x
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨V, hV⟩ := hc x
      exact key2 ⟨x, hV⟩ y (hy.trans (hj' V ⟨x, hV⟩)).symm
    · intro hx
      exact ⟨_, (hj' U ⟨x, hx⟩).symm⟩
  · obtain ⟨U, x, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective F b
    exact ⟨U, x, rfl⟩
end GlobalTheory.TorusQuotientGlue
