-- Prove2me | solution 1 for GlobalTheory.ZM.SegreCoord.projRep_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:21:28.342772+00:00
-- url     : https://prove2.me/submissions/019c2157-cedc-434e-9957-390cf45b0934

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_2d.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsProjByOfIsPullback
import Definitions.hex_61.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ProjectiveRepresentationPullbackCoordinates
import Definitions.hex_41.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SecCoordBcScaleUnique
import Definitions.hex_57.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SectionCoordinateVectorExistsLocallyStatement
import Definitions.hex_9e.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsSectionCoordinateVectorOfLocallyOnRingStatement
import Definitions.hex_4a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SegreCoordinates
import Theorems.hex_61.hex_91.Thm_GlobalTheory_ZM_SegreCoord_secCoord_box
import Theorems.hex_46.hex_ad.Thm_GlobalTheory_ZM_SegreCoord_spc
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc
import Theorems.hex_b1.hex_c7.Thm_GlobalTheory_ZM_SegreCoord_scale
import Theorems.hex_8a.hex_48.Thm_GlobalTheory_ZM_SegreCoord_eval_smul
import Theorems.hex_13.hex_75.Thm_GlobalTheory_ZM_SegreCoord_glue_points
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_ZM_SegreCoord_split_local
import Theorems.hex_51.hex_5e.Thm_GlobalTheory_ZM_SegreCoord_col_row
import Theorems.hex_2b.hex_03.Thm_GlobalTheory_ZM_SegreCoord_mem_graphIdeal
import Theorems.hex_d1.hex_e8.Thm_GlobalTheory_AbLaw_Segre_isLB_box
import Theorems.hex_29.hex_9f.Thm_GlobalTheory_ZM_Coord_scale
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.SegreCoord
open GlobalTheory.ZM.RepBC GlobalTheory.AbLaw.Segre
variable {X Y P : Scheme.{0}} (p : P ⟶ X) (q : P ⟶ Y) {H : LB X} {K : LB Y} {σ₁ σ₂ : Type}
  (s : σ₁ → H.Sec) (t : σ₂ → K.Sec)
namespace GlobalTheory.ZM.SegreCoord
theorem _root_.solution {R : Type} [CommRing R] {f : X ⟶ Sp R} {g : Y ⟶ Sp R} (sq : IsPullback p q f g)
    {I₁ : Ideal (MvPolynomial σ₁ R)} {I₂ : Ideal (MvPolynomial σ₂ R)} (h₁ : ProjRep I₁ f H s) (h₂ : ProjRep I₂ g K t) :
    ProjRep (graphIdeal (p ≫ f) H s p K t q) (p ≫ f) (box p q H K)
      (fun i : σ₁ × σ₂ => boxSec p q (s i.1) (t i.2)) := by
  have hB := isLB_box p q h₁.1 h₂.1
  refine ⟨hB, fun T _ β x w hx hw => ⟨?_, fun F hF => ?_⟩, fun T _ β w hw hI => ?_⟩
  · by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    letI := Ideal.Quotient.field m
    obtain ⟨a, b, ha, hb, e⟩ := split_local p q s t h₁.1 h₂.1 _ _ (bc hB hw (Ideal.Quotient.mk m))
    have ua := (h₁.2.1 _ ((Ideal.Quotient.mk m).comp β) _ a
      (by rw [Category.assoc, Category.assoc, hx, spc]) ha).1
    have ub := (h₂.2.1 _ ((Ideal.Quotient.mk m).comp β) _ b
      (by rw [Category.assoc, Category.assoc, ← sq.w, hx, spc]) hb).1
    have na : ∃ i, a i ≠ 0 := by
      by_contra! h
      exact bot_ne_top ((Ideal.span_eq_bot.2 (by rintro _ ⟨i, rfl⟩; exact h i)).symm.trans ua)
    have nb : ∃ i, b i ≠ 0 := by
      by_contra! h
      exact bot_ne_top ((Ideal.span_eq_bot.2 (by rintro _ ⟨i, rfl⟩; exact h i)).symm.trans ub)
    obtain ⟨i, hi⟩ := na
    obtain ⟨j, hj⟩ := nb
    refine mul_ne_zero hi hj ((congrFun e (i, j)).symm.trans ?_)
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.subset_span ⟨_, rfl⟩))
  · refine eq_zero_of_localization _ fun m hm => ?_
    obtain ⟨a, b, ha, hb, e⟩ := split_local p q s t h₁.1 h₂.1 _ _ (bc hB hw (algebraMap T (Localization.AtPrime m)))
    rw [MvPolynomial.eval₂_comp_left]
    have := (mem_graphIdeal p q s t _ F).1 hF _ ((algebraMap T (Localization.AtPrime m)).comp β) _ a b
      (by rw [Category.assoc, hx, spc]) ha hb
    rw [← e] at this
    exact this
  · refine glue_points hB _ β w hw fun T' _ φ k hk => ?_
    have hI' : ∀ F ∈ graphIdeal (p ≫ f) H s p K t q, MvPolynomial.eval₂ (φ.comp β) (fun i => φ (w i)) F = 0 := by
      intro F hF
      have := congrArg φ (hI F hF)
      rwa [MvPolynomial.eval₂_comp_left, map_zero] at this
    generalize φ.comp β = β' at hI'
    obtain ⟨v, hv⟩ : ∃ v : σ₁ × σ₂ → T', v = fun i => φ (w i) := ⟨_, rfl⟩
    replace hk : IsUnit (v k) := hv ▸ hk
    rw [← hv] at hI' ⊢
    have minor : ∀ i, v (i.1, k.2) * v (k.1, i.2) = v k * v i := by
      intro i
      have := hI' (MvPolynomial.X (i.1, k.2) * MvPolynomial.X (k.1, i.2) - MvPolynomial.X k * MvPolynomial.X i)
        ((mem_graphIdeal p q s t _ _).2 fun T _ β y a b _ _ _ => by simp; ring)
      simpa [sub_eq_zero] using this
    obtain ⟨y₁, ⟨e₁, c₁⟩, u₁⟩ := h₁.2.2 T' β' (fun i => v (i, k.2))
      (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨k.1, rfl⟩) hk) fun F hF => by
        have := hI' (MvPolynomial.rename (fun i => (i, k.2)) F)
          ((mem_graphIdeal p q s t _ _).2 fun T _ β y a b hy ha _ => by
            rw [MvPolynomial.eval₂_rename, ← eval_smul h₁ β (by rw [Category.assoc, hy]) ha (b k.2) hF]
            congr 1; funext i; exact _root_.mul_comm _ _)
        rwa [MvPolynomial.eval₂_rename] at this
    obtain ⟨y₂, ⟨e₂, c₂⟩, u₂⟩ := h₂.2.2 T' β' (fun j => v (k.1, j))
      (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨k.2, rfl⟩) hk) fun F hF => by
        have := hI' (MvPolynomial.rename (fun j => (k.1, j)) F)
          ((mem_graphIdeal p q s t _ _).2 fun T _ β y a b hy _ hb => by
            rw [MvPolynomial.eval₂_rename]
            exact eval_smul h₂ β (by rw [Category.assoc, ← sq.w, hy]) hb (a k.1) hF)
        rwa [MvPolynomial.eval₂_rename] at this
    refine ⟨sq.lift y₁ y₂ (e₁.trans e₂.symm), ⟨by rw [sq.lift_fst_assoc, e₁], ?_⟩, fun y hy => ?_⟩
    · have := scale hB (secCoord_box p q s t (sq.lift y₁ y₂ (e₁.trans e₂.symm)) _ _
        (by rw [sq.lift_fst]; exact c₁) (by rw [sq.lift_snd]; exact c₂)) hk.unit⁻¹
      convert this using 2 with i
      rw [minor, ← _root_.mul_assoc, IsUnit.val_inv_mul, _root_.one_mul]
    · obtain ⟨d₁, d₂⟩ := col_row p q s t h₁.1 h₂.1 y v hy.2 k hk
      apply sq.hom_ext
      · rw [sq.lift_fst]
        exact u₁ _ ⟨by rw [Category.assoc, hy.1], d₁⟩
      · rw [sq.lift_snd]
        exact u₂ _ ⟨by rw [Category.assoc, ← sq.w, hy.1], d₂⟩
end GlobalTheory.ZM.SegreCoord
