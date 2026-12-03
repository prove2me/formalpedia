-- Prove2me | solution 1 for GlobalTheory.TorsionLift.existsUnique_residue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:05:14.17743+00:00
-- url     : https://prove2.me/submissions/80ab0f29-bf1f-40ef-bb68-f771930198cf

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_1a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ReductionSurjectiveOfIsNilpotent
import Definitions.hex_45.hex_99.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteOfIsClosedSplitTorusOfPowEqOne
import Definitions.hex_35.hex_72.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueOfIsAdicComplete
import Theorems.hex_bd.hex_ac.Thm_GlobalTheory_TorsionLift_existsUnique_of_isAdicComplete
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_e2.hex_21.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_id
import Theorems.hex_d3.hex_a8.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_left
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply


section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap spMap_left spMap_comp spMap_id)
open IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.TorsionLift
variable {R : Type} [CommRing R] [IsLocalRing R] (G : Over (Spec (CommRingCat.of R))) [GrpObj G]
  [IsCommMonObj G] [Smooth G.hom]
private theorem sp_comp_algEquiv_iff {A B B' : Type} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    [CommRing B'] [Algebra R B'] (e : B ≃ₐ[R] B') (φ : A →ₐ[R] B) (y : sp A ⟶ G)
    (z : sp (R₀ := R) B' ⟶ G) :
    spMap ((e : B →ₐ[R] B').comp φ) ≫ y = z ↔
      spMap φ ≫ y = spMap (e.symm : B' →ₐ[R] B) ≫ z := by
  have h1 : spMap (e.symm : B' →ₐ[R] B) ≫ spMap (e : B →ₐ[R] B') = 𝟙 _ := by
    rw [spMap_comp, AlgEquiv.symm_comp, spMap_id]
  have h2 : spMap (e : B →ₐ[R] B') ≫ spMap (e.symm : B' →ₐ[R] B) = 𝟙 _ := by
    rw [spMap_comp, AlgEquiv.comp_symm, spMap_id]
  rw [← spMap_comp, Category.assoc]
  constructor
  · rintro rfl
    rw [reassoc_of% h1]
  · intro h
    rw [h, reassoc_of% h2]
private theorem sp_pow_comp_algHom {A B : Type} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    (φ : A →ₐ[R] B) (z : sp (R₀ := R) A ⟶ G) {N : ℕ} (hz : z ^ N = 1) : (spMap φ ≫ z) ^ N = 1 := by
  rw [← SqZero.ptsMap_apply, ← map_pow, hz, map_one]
end GlobalTheory.TorsionLift
namespace GlobalTheory
open TorsionLift
end GlobalTheory
end

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap spMap_left spMap_comp spMap_id)
open IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TorsionLift
variable {R : Type} [CommRing R] [IsLocalRing R] (G : Over (Spec (CommRingCat.of R))) [GrpObj G]
  [IsCommMonObj G] [Smooth G.hom]
namespace GlobalTheory.TorsionLift
theorem _root_.solution [IsAdicComplete (maximalIdeal R) R] {N : ℕ}
    (hN : IsUnit (N : R)) (y₀ : sp (R₀ := R) (ResidueField R) ⟶ G) (hy₀ : y₀ ^ N = 1) :
    ∃! y : sp R ⟶ G, y ^ N = 1 ∧ spMap (Algebra.ofId R (ResidueField R)) ≫ y = y₀ := by
  have hm : maximalIdeal R ^ (0 + 1) = maximalIdeal R := pow_one _
  let e : (R ⧸ maximalIdeal R ^ (0 + 1)) ≃ₐ[R] ResidueField R := Ideal.quotientEquivAlgOfEq R hm
  have he : (e : (R ⧸ maximalIdeal R ^ (0 + 1)) →ₐ[R] ResidueField R).comp
      (Ideal.Quotient.mkₐ R (maximalIdeal R ^ (0 + 1))) = Algebra.ofId R (ResidueField R) :=
    Subsingleton.elim _ _
  obtain ⟨y, ⟨hy1, hy2⟩, huniq⟩ := existsUnique_of_isAdicComplete G (maximalIdeal R) hN _
    (sp_pow_comp_algHom G (e.symm : ResidueField R →ₐ[R] R ⧸ maximalIdeal R ^ (0 + 1)) y₀ hy₀)
  refine ⟨y, ⟨hy1, ?_⟩, fun y' ⟨h1, h2⟩ => huniq y' ⟨h1, ?_⟩⟩
  · rw [← he]
    exact (sp_comp_algEquiv_iff G e _ y y₀).2 hy2
  · rw [← he] at h2
    exact (sp_comp_algEquiv_iff G e _ y' y₀).1 h2
end GlobalTheory.TorsionLift
