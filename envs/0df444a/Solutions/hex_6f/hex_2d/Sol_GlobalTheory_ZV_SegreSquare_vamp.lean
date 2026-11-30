-- Prove2me | solution 1 for GlobalTheory.ZV.SegreSquare.vamp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:06:16.172916+00:00
-- url     : https://prove2.me/submissions/2a88b471-bde7-4387-9ceb-8e5b68be53ac

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_61.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ProjectiveRepresentationPullbackCoordinates
import Definitions.hex_69.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSegreCoordinates
import Definitions.hex_27.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_VampIsoOfSegreCoordinates
import Theorems.hex_00.hex_c6.Thm_GlobalTheory_ZV_SegreSquare_locus_eq
import Theorems.hex_b5.hex_ec.Thm_GlobalTheory_ZV_SegreSquare_cover
import Theorems.hex_51.hex_a6.Thm_GlobalTheory_ZV_SegreSquare_gs_ratio
import Theorems.hex_a7.hex_d6.Thm_GlobalTheory_SegreCoord_gs_appLE
import Theorems.hex_40.hex_26.Thm_GlobalTheory_ZM_RepBC_appLE_appLE
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory.ZV
noncomputable section
open GlobalTheory GlobalTheory.ZV GlobalTheory.ZV.SegreSquare
open GlobalTheory.SegreCoord
variable {X Y : Scheme.{0}} {σ τ : Type}
variable {M : LB X} {th : σ → M.Sec} {p q : Y ⟶ X} {M₂ : LB Y} {th₂ : σ × σ → M₂.Sec}
variable (hM : M.IsLB) (hM₂ : M₂.IsLB)
  (G : ∀ (y : Y) {j k : M.ι} {l : M₂.ι}, p y ∈ M.U j → q y ∈ M.U k → y ∈ M₂.U l →
    ∃ u : (Y.presheaf.stalk y)ˣ, ∀ i : σ × σ,
      gs p y _ ((th i.1).f j) * gs q y _ ((th i.2).f k) = u * gs (𝟙 Y) y _ ((th₂ i).f l))
include hM hM₂ G
namespace GlobalTheory.ZV.SegreSquare
theorem _root_.solution {K : Type} [Field K] {s : X ⟶ Sp K} (sq : IsPullback p q s s) (hV : VAmp s M th) :
    VAmp (p ≫ s) M₂ th₂ := by
  refine ⟨cover hM hM₂ G hV.1, fun a => ?_⟩
  obtain ⟨aff₁, r₁, hr₁, sj₁⟩ := hV.2 a.1
  obtain ⟨aff₂, r₂, hr₂, sj₂⟩ := hV.2 a.2
  obtain ⟨g₁, o₁⟩ := gs_ratio hM hr₁
  obtain ⟨g₂, o₂⟩ := gs_ratio hM hr₂
  have loc := locus_eq hM hM₂ G a
  have l₁ := loc.le.trans inf_le_left
  have l₂ := loc.le.trans inf_le_right
  refine ⟨?_, fun b => (p.appLE _ _ l₁).hom (r₁ b.1) * (q.appLE _ _ l₂).hom (r₂ b.2), fun b l => fn_ext fun y hy => ?_, ?_⟩
  · have : IsAffine _ := aff₁
    have : IsAffine _ := aff₂
    have : IsAffine _ := isAffineOpen_top (Spec (CommRingCat.of K))
    exact .of_isIso (Scheme.Hom.isPullback_resLE sq (US := ⊤) le_top le_top loc).isoPullback.hom
  · obtain ⟨j, hj⟩ := exists_chart hM (p y)
    obtain ⟨k, hk⟩ := exists_chart hM (q y)
    obtain ⟨u, hu⟩ := G y hj hk hy.2
    rw [gs_res _ y _ hy, gs_mul _ y _ hy, gs_res _ y _ hy, gs_res _ y _ hy, gs_mul _ y _ hy.1,
      SegreCoord.gs_appLE p y l₁ hy.1, SegreCoord.gs_appLE q y l₂ hy.1]
    refine u.isUnit.mul_left_cancel ?_
    rw [← hu b, mul_left_comm, ← hu a, g₁ p y b.1 (l₁ hy.1) hj, g₂ q y b.2 (l₂ hy.1) hk, mul_mul_mul_comm]
  · have po := (isIso_pushoutSection_iff sq (US := ⊤) le_top le_top loc).1
      (isIso_pushoutSection_of_isAffineOpen sq _ _ _ (isAffineOpen_top _) aff₂ aff₁)
    let φ := MvPolynomial.eval₂Hom (RingHom.comp ((p ≫ s).appLE ⊤ (Out.nonzeroLocus (th₂ a)) le_top).hom
      (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom)
      (fun b : σ × σ => (p.appLE _ _ l₁).hom (r₁ b.1) * (q.appLE _ _ l₂).hom (r₂ b.2))
    suffices h : φ.range = ⊤ by
      intro f
      obtain ⟨F, hF⟩ := (RingHom.range_eq_top.1 h) f
      exact ⟨F, hF.symm⟩
    rw [← top_le_iff, ← CommRingCat.closure_range_union_range_eq_top_of_isPushout po, Subring.closure_le]
    rintro _ (⟨d, rfl⟩ | ⟨d, rfl⟩)
    · obtain ⟨F, rfl⟩ := sj₁ d
      change (p.appLE _ _ l₁).hom _ ∈ φ.range
      induction F using MvPolynomial.induction_on with
      | C c =>
        refine ⟨MvPolynomial.C c, ?_⟩
        rw [MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂_C, RingHom.comp_apply, RingHom.comp_apply]
        exact (RepBC.appLE_appLE p s _ _ _ _).symm
      | add F G hF hG => rw [MvPolynomial.eval₂_add, map_add]; exact Subring.add_mem _ hF hG
      | mul_X F i hF =>
        rw [MvPolynomial.eval₂_mul, map_mul]
        refine Subring.mul_mem _ hF ⟨MvPolynomial.X (i, a.2), ?_⟩
        simp only [φ, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂_X, o₂, map_one, mul_one]
    · obtain ⟨F, rfl⟩ := sj₂ d
      change (q.appLE _ _ l₂).hom _ ∈ φ.range
      induction F using MvPolynomial.induction_on with
      | C c =>
        refine ⟨MvPolynomial.C c, ?_⟩
        rw [MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂_C, sq.w, RingHom.comp_apply, RingHom.comp_apply]
        exact (RepBC.appLE_appLE q s _ _ _ _).symm
      | add F G hF hG => rw [MvPolynomial.eval₂_add, map_add]; exact Subring.add_mem _ hF hG
      | mul_X F i hF =>
        rw [MvPolynomial.eval₂_mul, map_mul]
        refine Subring.mul_mem _ hF ⟨MvPolynomial.X (a.1, i), ?_⟩
        simp only [φ, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂_X, o₁, map_one, one_mul]
end GlobalTheory.ZV.SegreSquare
