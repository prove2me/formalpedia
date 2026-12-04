-- Prove2me | solution 1 for GlobalTheory.TUniq.exists_local_compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:00:45.967498+00:00
-- url     : https://prove2.me/submissions/c1f030ea-95f2-496d-bf43-299576d3c5af

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_bb.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SecCoordOfRatio
import Definitions.hex_41.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SecCoordBcScaleUnique
import Definitions.hex_61.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ProjectiveRepresentationPullbackCoordinates
import Definitions.hex_7e.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaEmbeddingSectionsBaseChangeAffine
import Definitions.hex_e7.hex_21.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MemIdealOfOfDense
import Definitions.hex_ea.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SpMapCompRingHomComp
import Definitions.hex_61.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSchemeMapOfProjectiveCoordinates
import Definitions.hex_49.hex_91.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLocalMultiplicationPullbackThetaEmbedding
import Definitions.hex_ee.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaConstantsLocallyOnBase
import Definitions.hex_29.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsAlgClosedJoinOfMemRange
import Definitions.hex_fb.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LbIsoOfCompat
import Definitions.hex_f0.hex_82.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FixGeometricTorsion
import Definitions.hex_2c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelIsoUniqueOfDenseCommonFibres
import Theorems.hex_38.hex_3a.Thm_GlobalTheory_TUniq_exists_lift
import Theorems.hex_ee.hex_ef.Thm_GlobalTheory_TUniq_coord_agree
import Theorems.hex_00.hex_f2.Thm_GlobalTheory_TUniq_exists_common_emb
import Theorems.hex_62.hex_91.Thm_GlobalTheory_TUniq_idealOf_le
import Theorems.hex_83.hex_1b.Thm_GlobalTheory_AmpleSpan_IsRatio_unique
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_07.hex_e2.Thm_GlobalTheory_ConstFam_SecThrough_unique
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_65.hex_4f.Thm_GlobalTheory_PushInv_exists_lift
import Theorems.hex_37.hex_6f.Thm_GlobalTheory_SegreCoord_Loc_unique
import Theorems.hex_fc.hex_37.Thm_GlobalTheory_SegreCoord_exists_secCoord
import Theorems.hex_1c.hex_e2.Thm_GlobalTheory_SmallExtLift_exists_lift
import Theorems.hex_91.hex_6c.Thm_GlobalTheory_SmoothDescent_exists_lift
import Theorems.hex_c3.hex_af.Thm_GlobalTheory_TUniq_Compat_unique
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_ZM_Coord_unique
import Theorems.hex_64.hex_c0.Thm_GlobalTheory_ZM_LocalCoord_exists_chart
import Theorems.hex_2f.hex_07.Thm_GlobalTheory_ZM_RepMap_exists_map_of_coord
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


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
open GlobalTheory GlobalTheory.TUniq
open ReciprocityTheory.ChartRestriction.G.Out
variable {o : Type} [CommRing o] {g N' : ℕ} {J : Type} {b : TBase o (N' ^ 2)} {S : Scheme.{0}} {s : S ⟶ Sp o}
namespace GlobalTheory.TUniq
theorem _root_.solution [IsReduced S] (h₁ : Laws) (h₂ : Laws2) {t t' : TObj g (N' ^ 2) J b s} {Sg : Set S}
    (hd : Dense Sg) (hg : GeoGood t t' Sg) {m : ℕ} (h2 : 2 ≤ m) (hm : m ^ 2 ∣ N') (ho : Odd N') (p : t.A.left) :
    ∃ (X : Scheme.{0}) (c : X ⟶ t.A.left) (f : X ⟶ t'.A.left), IsOpenImmersion c ∧ p ∈ Set.range c ∧
      Compat t t' c f := by
  have hm' : m ∣ N' := (dvd_pow_self m two_ne_zero).trans hm
  have ho' : Odd m := ho.of_dvd_nat hm'
  obtain ⟨R, _, x, σ, σ', hx, ⟨q, hq⟩, H, H', P, P'⟩ := exists_common_emb h₁ h₂ t t' h2 hm ho (t.A.hom p)
  obtain ⟨f, f₁, -, f₂, -⟩ := GlobalTheory.ZM.RepMap.exists_map_of_coord R _ _ _ _ _ (fst (Over.mk x) t.A).left _ _ σ' σ P' P.1
    fun B _ β y v hy hv => ⟨(P.2.1 B β y v hy hv).1,
      fun F hF => (P.2.1 B β y v hy hv).2 F (idealOf_le h₁ h₂ hd hg hm' ho' x H H' hF)⟩
  have w : ∀ A : Over S, (snd (Over.mk x) A).left ≫ A.hom = (fst (Over.mk x) A).left ≫ x := fun A =>
    (Over.w _).trans (Over.w (fst (Over.mk x) A)).symm
  refine ⟨_, (snd (Over.mk x) t.A).left, f ≫ (snd (Over.mk x) t'.A).left,
    inferInstanceAs (IsOpenImmersion (pullback.snd x t.A.hom)), ?_, ?_,
    fun K _ _ su u x₁ ψ ψ' a a' B _ z y hy => ?_⟩
  · obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := x) (g := t.A.hom) q p hq
    exact ⟨z, hz⟩
  · rw [Category.assoc, w, w, ← Category.assoc, f₁]
  have e₀ : (y ≫ (fst (Over.mk x) t.A).left) ≫ x = z ≫ u.A.hom ≫ x₁ := by
    rw [Category.assoc, ← w, ← Category.assoc, hy, Category.assoc, a.1.1.w]
  have hr : Set.range x₁ ⊆ Set.range x := by
    rintro _ ⟨r, rfl⟩
    refine ⟨(y ≫ (fst (Over.mk x) t.A).left) (default : PrimeSpectrum B), ?_⟩
    exact (congrArg (fun q => q (default : PrimeSpectrum B)) (e₀.trans (Category.assoc _ _ _).symm)).trans
      (congrArg x₁ (Subsingleton.elim (α := PrimeSpectrum K) _ _))
  have l := IsOpenImmersion.lift_fac x x₁ hr
  have e₁ : y ≫ (fst (Over.mk x) t.A).left = z ≫ u.A.hom ≫ IsOpenImmersion.lift x x₁ hr := by
    rw [← cancel_mono x, e₀, Category.assoc, Category.assoc, l]
  obtain ⟨y', c₁, c₂⟩ := exists_lift (A := t'.A) (T := Over.mk x) (y ≫ (fst (Over.mk x) t.A).left) (z ≫ ψ') (by
    rw [Category.assoc z, a'.1.1.w]
    exact e₀)
  obtain ⟨k, hk⟩ := exists_chart P.1 (y (default : PrimeSpectrum B))
  obtain ⟨v, hv⟩ := SegreCoord.exists_secCoord (th := σ) P.1 (x := y) (k := k) fun r => by
    rw [Subsingleton.elim (α := PrimeSpectrum B) r default]; exact hk
  have hv' := coord_agree h₁ h₂ hm' ho' (inferInstanceAs (IsAffine (Spec _))) H H' a a' _ l z e₁ hy
    (c₁.trans e₁) c₂ hv
  obtain ⟨β, hβ⟩ := Spec.map_surjective (y ≫ (fst (Over.mk x) t.A).left)
  obtain ⟨k₁, k₂⟩ := P'.2.1 B β.hom y' v (c₁.trans hβ.symm) hv'
  have e : y ≫ f = y' := (P'.2.2 B β.hom v k₁ k₂).unique
    ⟨by rw [Category.assoc, f₁]; exact hβ.symm, (f₂ B y v).1 hv⟩ ⟨c₁.trans hβ.symm, hv'⟩
  rw [← Category.assoc, e, c₂]
end GlobalTheory.TUniq
