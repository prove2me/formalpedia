-- Prove2me | solution 1 for GlobalTheory.HomDescent.tangent_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:08:10.75995+00:00
-- url     : https://prove2.me/submissions/075c37b7-a8c5-4de2-b738-03ab12e87ed1

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLinearOfIsMonHom
import Definitions.hex_0f.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SpecialisationNumberFieldAndCountableValues
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MorphismsSpreadOutToFgSubalgebra
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_be.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolCountableAndTangentExt
import Theorems.hex_b2.hex_35.Thm_GlobalTheory_HomDescent_spMap_ptBC_eq
import Theorems.hex_b5.hex_29.Thm_GlobalTheory_HomDescent_surjective_spMap_map_fst
import Theorems.hex_8c.hex_20.Thm_GlobalTheory_PolBaseChange_eSec_comm
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.HomDescent
open GlobalTheory.Spread
variable {k : Type} [CommRing k] {C : Type} [CommRing C] [Algebra k C] {A A' : Over (Sp k)} [GrpObj A] [GrpObj A']
namespace GlobalTheory.HomDescent
theorem _root_.solution {R : Type} [CommRing R] [Algebra k R]
    (f : (Over.pullback (spMap (algebraMap k R))).obj A ⟶ (Over.pullback (spMap (algebraMap k R))).obj A')
    [IsMonHom f] (v : epsR C ⟶ (Over.pullback (spMap (algebraMap k C))).obj A) (hv : IsTangent v)
    (x : Sp (R ⊗[k] DualNumber C)) :
    (ptBC A.hom _ (tangent_over v) R ≫ f.left ≫ pullback.fst _ _) x ∈ Set.range (eSec A') := by
  obtain ⟨y, rfl⟩ := surjective_spMap_map_fst x
  have z : ∀ (G : Over (Sp k)) [GrpObj G] (T : Type) [CommRing T] [Algebra k T],
      eSec ((Over.pullback (spMap (algebraMap k T))).obj G) ≫ pullback.fst _ _ =
        spMap (algebraMap k T) ≫ eSec G := fun G _ T _ _ =>
    PolBaseChange.eSec_comm (isGrpPullback_pullback G _)
  have e₁ : spMap (Algebra.TensorProduct.map (AlgHom.id k R)
      ((TrivSqZeroExt.fstHom C C C).restrictScalars k)).toRingHom ≫ ptBC A.hom _ (tangent_over v) R =
      spMap (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] C).toRingHom ≫
        eSec ((Over.pullback (spMap (algebraMap k R))).obj A) := by
    apply spMap_ptBC_eq
    · have e : ((Algebra.TensorProduct.map (AlgHom.id k R)
          ((TrivSqZeroExt.fstHom C C C).restrictScalars k)).toRingHom.comp
          (Algebra.TensorProduct.includeRight : _ →ₐ[k] R ⊗[k] DualNumber C).toRingHom) =
          (Algebra.TensorProduct.includeRight : C →ₐ[k] R ⊗[k] C).toRingHom.comp
            (TrivSqZeroExt.fstHom C C C).toRingHom := by
        refine RingHom.ext fun b => ?_
        simp
      have hv' : spMap (TrivSqZeroExt.fstHom C C C).toRingHom ≫ v.left ≫ pullback.fst _ _ =
          spMap (algebraMap k C) ≫ eSec A := by
        rw [← Category.assoc]
        exact (congrArg (· ≫ _) hv).trans (z A C)
      rw [e, ← spMap_comp, Category.assoc, Category.assoc]
      erw [hv', z A R]
      rw [← Category.assoc, ← Category.assoc, spMap_algHom_comp, spMap_algHom_comp]
    · have h : eSec ((Over.pullback (spMap (algebraMap k R))).obj A) ≫ pullback.snd _ _ = 𝟙 _ :=
        Over.w η[(Over.pullback (spMap (algebraMap k R))).obj A]
      rw [Category.assoc]
      erw [h, Category.comp_id]
      congr 1
  have e₂ : eSec ((Over.pullback (spMap (algebraMap k R))).obj A) ≫ f.left =
      eSec ((Over.pullback (spMap (algebraMap k R))).obj A') :=
    congrArg (fun a => a.left) (IsMonHom.one_hom f)
  have e₃ : spMap (Algebra.TensorProduct.map (AlgHom.id k R)
      ((TrivSqZeroExt.fstHom C C C).restrictScalars k)).toRingHom ≫ ptBC A.hom _ (tangent_over v) R ≫
        f.left ≫ pullback.fst _ _ = (spMap (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] C).toRingHom ≫
          spMap (algebraMap k R)) ≫ eSec A' := by
    rw [← Category.assoc, e₁, Category.assoc, Category.assoc, ← z A' R, ← e₂]
    exact congrArg (_ ≫ ·) (Category.assoc _ _ _).symm
  exact ⟨_, (congrArg (fun a => a y) e₃).symm⟩
end GlobalTheory.HomDescent
