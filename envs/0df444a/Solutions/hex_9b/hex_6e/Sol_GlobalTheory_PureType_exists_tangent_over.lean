-- Prove2me | solution 1 for GlobalTheory.PureType.exists_tangent_over
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T07:40:37.700283+00:00
-- url     : https://prove2.me/submissions/539c0ce3-8cb5-405f-b507-1a1841d8f813

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_e8.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_FiniteDimensionalBase
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory
open GlobalTheory.PureType
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.PureType
theorem _root_.solution {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {G : Over (Sp R)} {G' : Over (Sp R')}
    [GrpObj G] [GrpObj G'] {φ : G'.left ⟶ G.left} (h : IsGrpPullback G' G (spMap f) φ) {v : epsR R ⟶ G}
    (hv : IsTangent v) : ∃ v' : epsR R' ⟶ G', IsTangent v' ∧ v'.left ≫ φ = spMap (Chart.dualMapR f) ≫ v.left := by
  have w : (spMap (Chart.dualMapR f) ≫ v.left) ≫ G.hom = spMap (algebraMap R' (DualNumber R')) ≫ spMap f := by
    rw [Category.assoc, Over.w v]
    show Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext a <;> simp [Chart.dualMapR, TrivSqZeroExt.algebraMap_eq_inl]
  have he : η[G'].left ≫ φ = spMap f ≫ η[G].left := by
    have e := congrArg (fun z => z.left) (map_one (pushHom h (𝟙_ (Over (Sp R')))))
    have e₁ : (1 : 𝟙_ (Over (Sp R')) ⟶ G') = η[G'] := by rw [Hom.one_def]; simp
    rw [e₁] at e
    refine e.trans ?_
    show (toUnit _ ≫ η[G]).left = _
    simp
  refine ⟨Over.homMk (h.1.lift _ _ w) (h.1.lift_snd _ _ w), ?_, h.1.lift_fst _ _ w⟩
  apply h.1.hom_ext
  · show (_ ≫ h.1.lift _ _ w) ≫ φ = _
    rw [Category.assoc, h.1.lift_fst, he, ← hv, ← Category.assoc, ← Category.assoc]
    congr 1
    show Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext a <;> simp [Chart.dualMapR, TrivSqZeroExt.algebraMap_eq_inl]
  · show (_ ≫ h.1.lift _ _ w) ≫ G'.hom = _
    rw [Category.assoc, h.1.lift_snd, Over.w η[G']]
    show Spec.map _ ≫ Spec.map _ = 𝟙 _
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
end GlobalTheory.PureType
