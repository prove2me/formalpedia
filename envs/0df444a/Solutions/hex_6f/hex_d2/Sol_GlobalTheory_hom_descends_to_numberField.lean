-- Prove2me | solution 1 for GlobalTheory.hom_descends_to_numberField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:33:23.784682+00:00
-- url     : https://prove2.me/submissions/8b65bb33-7d2b-448a-8569-d6c4e5becd7b

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLinearOfIsMonHom
import Definitions.hex_0f.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SpecialisationNumberFieldAndCountableValues
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MorphismsSpreadOutToFgSubalgebra
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_be.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolCountableAndTangentExt
import Theorems.hex_2d.hex_b7.Thm_GlobalTheory_HomDescent_countable_and_tangent_ext
import Theorems.hex_86.hex_df.Thm_GlobalTheory_HomDescent_specialise_eq_of_countable
import Theorems.hex_c3.hex_6c.Thm_GlobalTheory_HomDescent_exists_specialise
import Theorems.hex_ff.hex_5a.Thm_GlobalTheory_HomDescent_spMap_map_ptBC
import Theorems.hex_75.hex_b7.Thm_GlobalTheory_HomDescent_tangent_factor
import Theorems.hex_79.hex_ab.Thm_GlobalTheory_HomDescent_tangent_range
import Theorems.hex_9b.hex_55.Thm_GlobalTheory_HomDescent_exists_fg_isMonHom
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_b7.hex_d1.Thm_GlobalTheory_exists_specialisation_finite
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory
open HomDescent Spread
namespace GlobalTheory
theorem _root_.solution : ThetaUnifAV → Out.PolBaseChangeSt →
    ∀ (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (P P' : Out.PolAV (Sp k))
    (f : (Over.pullback (spMap (algebraMap k ℂ))).obj P.A ⟶ (Over.pullback (spMap (algebraMap k ℂ))).obj P'.A),
    IsMonHom f →
  ∃ (K₁ : IntermediateField k ℂ)
    (f₁ : (Over.pullback (spMap (algebraMap k K₁))).obj P.A ⟶ (Over.pullback (spMap (algebraMap k K₁))).obj P'.A)
    (j : pullback P.A.hom (spMap (algebraMap k ℂ)) ⟶ pullback P.A.hom (spMap (algebraMap k K₁))),
    FiniteDimensional k K₁ ∧ IsMonHom f₁ ∧ j ≫ pullback.fst _ _ = pullback.fst _ _ ∧
    j ≫ pullback.snd _ _ = pullback.snd _ _ ≫ spMap K₁.val.toRingHom ∧
    j ≫ f₁.left ≫ pullback.fst _ _ = f.left ≫ pullback.fst _ _ := by
  intro hT hB k _ P P' f hf
  have := P.isAb.proper
  have := P'.isAb.proper
  have := P.isAb.smooth
  have := P'.isAb.smooth
  obtain ⟨R, fR, hR, hm, hfR⟩ := exists_fg_isMonHom f
  obtain ⟨K₁, ρ, hK, -, hρ⟩ := exists_specialisation_finite R hR 1 one_ne_zero
  obtain ⟨f₁, hf₁, e₁⟩ := exists_specialise fR ρ
  refine ⟨K₁, f₁, bcMap P.A.hom K₁.val, hK, hf₁, bcMap_fst _ _, bcMap_snd _ _, ?_⟩
  choose g hg eg using fun σ : R →ₐ[k] ℂ => exists_specialise fR σ
  obtain ⟨hc, hext⟩ := countable_and_tangent_ext hT hB (spMap (algebraMap k ℂ)) P P'
  have main : g (K₁.val.comp ρ) = f := by
    refine hext _ _ (hg _) hf fun v hv => ?_
    obtain ⟨U, hU, h0, -⟩ := exists_isAffineOpen_mem_and_subset
      (X := P'.A.left) (x := eSec P'.A (default : Sp k)) (U := ⊤) trivial
    have e : ∀ σ : R →ₐ[k] ℂ, spMap (Algebra.TensorProduct.map σ (AlgHom.id k (DualNumber ℂ))).toRingHom ≫
        ptBC P.A.hom _ (tangent_over v) R ≫ fR.left ≫ pullback.fst _ _ =
        ptBC P.A.hom _ (tangent_over v) ℂ ≫ (g σ).left ≫ pullback.fst _ _ := fun σ =>
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (spMap_map_ptBC P.A.hom (tangent_over v) σ)).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eg σ).symm)))
    have h := specialise_eq_of_countable k R hR
      (ptBC P.A.hom _ (tangent_over v) R ≫ fR.left ≫ pullback.fst _ _) U hU
      (fun x => by
        obtain ⟨y, hy⟩ := tangent_range fR v hv x
        rw [← hy, Subsingleton.elim (α := Sp k) y default]
        exact h0)
      ((hc.image fun a => ptBC P.A.hom _ (tangent_over v) ℂ ≫ a.left ≫ pullback.fst _ _).mono (by
        rintro _ ⟨σ, rfl⟩
        exact ⟨g σ, hg σ, (e σ).symm⟩))
      (K₁.val.comp ρ) hρ
    have a : (g R.val).left ≫ pullback.fst _ _ = f.left ≫ pullback.fst _ _ :=
      (eg R.val).trans hfR
    replace h := (e _).symm.trans (h.trans ((e _).trans (congrArg (_ ≫ ·) a)))
    obtain ⟨m, hm⟩ := tangent_factor v
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · have b : ∀ c : pullback P.A.hom (spMap (algebraMap k ℂ)) ⟶ P'.A.left,
          m ≫ ptBC P.A.hom _ (tangent_over v) ℂ ≫ c = v.left ≫ c := fun c =>
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ c) hm)
      exact (Category.assoc _ _ _).trans ((b _).symm.trans ((congrArg (m ≫ ·) h).trans
        ((b _).trans (Category.assoc _ _ _).symm)))
    · exact (Over.w _).trans (Over.w _).symm
  rw [← main]
  exact (congrArg (_ ≫ ·) e₁).trans ((bcMap_comp_assoc P.A.hom ρ K₁.val _).trans (eg _).symm)
end GlobalTheory
