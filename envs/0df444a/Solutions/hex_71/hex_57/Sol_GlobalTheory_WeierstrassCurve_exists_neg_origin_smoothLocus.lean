-- Prove2me | solution 1 for GlobalTheory.WeierstrassCurve.exists_neg_origin_smoothLocus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:34:18.821135+00:00
-- url     : https://prove2.me/submissions/0b32db27-3c02-492a-bc78-f3d79d672e89

import Mathlib
import Definitions.hex_80.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_OverHomEqIffForallIsAlgClosedAlgebra
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ce.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_OpensRangeChartYSupOpensRangeChartZ
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_8b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsNegOriginSmoothLocus
import Theorems.hex_8a.hex_4a.Thm_GlobalTheory_WeierstrassCurve_SmoothNeg_ptHom_negMap
import Theorems.hex_20.hex_4a.Thm_GlobalTheory_WeierstrassCurve_SmoothNeg_negMap_toSpec
import Theorems.hex_14.hex_93.Thm_GlobalTheory_WeierstrassCurve_SmoothNeg_range_subset_of_forall_field
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_dc.hex_75.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_apply
import Theorems.hex_e2.hex_74.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_symm_zeroOver
import Theorems.hex_4f.hex_1f.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_some
import Theorems.hex_cf.hex_a0.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_toAffineLift
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_zero
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_75.hex_29.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_apply
import Theorems.hex_cc.hex_23.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_symm_zeroOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_some
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_toAffineLift
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_zero
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_symm_zeroOver


attribute [reassoc] GlobalTheory.WeierstrassCurve.SmoothNeg.ptHom_negMap

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory
open GlobalTheory.WeierstrassCurve
open SmoothNeg
namespace GlobalTheory.WeierstrassCurve
theorem _root_.solution :
    ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] (W : WeierstrassCurve R) (U : (GlobalTheory.WeierstrassCurve.scheme W).Opens), (∀ (k : Type) [Field k] (ρ : R →+* k) (P : Fin 3 → k) (h : GlobalTheory.WeierstrassCurve.IsUnimodularSol (W.map ρ) P), ⊤ ≤ GlobalTheory.WeierstrassCurve.ptHom W ρ P h ⁻¹ᵁ U ↔ (W.map ρ).toProjective.Nonsingular P) → ∃ (neg : (Over.mk (U.ι ≫ GlobalTheory.WeierstrassCurve.toSpec W)) ⟶ (Over.mk (U.ι ≫ GlobalTheory.WeierstrassCurve.toSpec W))) (o : 𝟙_ _ ⟶ (Over.mk (U.ι ≫ GlobalTheory.WeierstrassCurve.toSpec W))), o.left ≫ U.ι = GlobalTheory.WeierstrassCurve.zero W ∧ ∀ (k : Type) [Field k] (ρ : R →+* k) (x : Over.mk (Spec.map (CommRingCat.ofHom ρ)) ⟶ (Over.mk (U.ι ≫ GlobalTheory.WeierstrassCurve.toSpec W))) (P : Fin 3 → k) (hP : GlobalTheory.WeierstrassCurve.IsUnimodularSol (W.map ρ) P), x.left ≫ U.ι = GlobalTheory.WeierstrassCurve.ptHom W ρ P hP → ∃ h : GlobalTheory.WeierstrassCurve.IsUnimodularSol (W.map ρ) ((W.map ρ).toProjective.neg P), (x ≫ neg).left ≫ U.ι = GlobalTheory.WeierstrassCurve.ptHom W ρ _ h := by
  intro R _ _ _ W U hU
  have hneg : Set.range (U.ι ≫ negMap W) ⊆ Set.range U.ι := by
    refine range_subset_of_forall_field _ U fun k _ x => ?_
    obtain ⟨ρ, hρ⟩ := Spec.map_surjective (x ≫ U.ι ≫ toSpec W)
    obtain ⟨P, hP, e⟩ := exists_eq_ptHom W ρ.hom (x ≫ U.ι) (by simpa using hρ.symm)
    have hns : (W.map ρ.hom).toProjective.Nonsingular P := by
      rw [← hU k ρ.hom P hP, ← e]
      intro y _
      simp
    rw [← Category.assoc, e, ptHom_negMap, hU]
    exact WeierstrassCurve.Projective.nonsingular_neg hns
  have hzero : Set.range (zero W) ⊆ Set.range U.ι := by
    refine range_subset_of_forall_field _ U fun k _ x => ?_
    obtain ⟨ρ, rfl⟩ := Spec.map_surjective x
    have := SpecMap_zero W ρ.hom
    rw [CommRingCat.ofHom_hom] at this
    rw [this, hU]
    exact WeierstrassCurve.Projective.nonsingular_zero
  refine ⟨Over.homMk (IsOpenImmersion.lift U.ι (U.ι ≫ negMap W) hneg) ?_,
    Over.homMk (IsOpenImmersion.lift U.ι (zero W) hzero) ?_, ?_, ?_⟩
  · change IsOpenImmersion.lift U.ι (U.ι ≫ negMap W) hneg ≫ U.ι ≫ toSpec W = U.ι ≫ toSpec W
    rw [IsOpenImmersion.lift_fac_assoc, Category.assoc, negMap_toSpec]
  · change IsOpenImmersion.lift U.ι (zero W) hzero ≫ U.ι ≫ toSpec W = 𝟙 _
    rw [IsOpenImmersion.lift_fac_assoc, zero_toSpec]
  · exact IsOpenImmersion.lift_fac _ _ _
  · intro k _ ρ x P hP e
    refine ⟨isUnimodularSol_neg hP, ?_⟩
    change (x.left ≫ IsOpenImmersion.lift U.ι (U.ι ≫ negMap W) hneg) ≫ U.ι = _
    rw [Category.assoc, IsOpenImmersion.lift_fac, ← ptHom_negMap W ρ P hP, ← e]
    exact (Category.assoc _ _ _).symm
end GlobalTheory.WeierstrassCurve
