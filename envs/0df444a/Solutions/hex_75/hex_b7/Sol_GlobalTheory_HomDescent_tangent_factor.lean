-- Prove2me | solution 1 for GlobalTheory.HomDescent.tangent_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:06:24.041192+00:00
-- url     : https://prove2.me/submissions/9e6e080c-f55e-4b68-8274-b489f2ed302b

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
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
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
theorem _root_.solution (v : epsR C ⟶ (Over.pullback (spMap (algebraMap k C))).obj A) :
    ∃ m : Sp (DualNumber C) ⟶ Sp (C ⊗[k] DualNumber C), m ≫ ptBC A.hom _ (tangent_over v) C = v.left := by
  have h : v.left ≫ pullback.snd _ _ = spMap (algebraMap C (DualNumber C)) := Over.w v
  refine ⟨spMap (Algebra.TensorProduct.lift (IsScalarTower.toAlgHom k C (DualNumber C)) (AlgHom.id k _)
    fun _ _ => Commute.all _ _).toRingHom, spMap_ptBC_eq _ _ _ _ ?_ ?_⟩
  · have e : ((Algebra.TensorProduct.lift (IsScalarTower.toAlgHom k C (DualNumber C)) (AlgHom.id k _)
        fun _ _ => Commute.all _ _).toRingHom.comp
        (Algebra.TensorProduct.includeRight : _ →ₐ[k] C ⊗[k] DualNumber C).toRingHom) = RingHom.id _ := by
      refine RingHom.ext fun b => ?_
      simp
    rw [e]
    exact ((congrArg (· ≫ _) (Spec.map_id _)).trans (Category.id_comp _)).symm
  · refine h.trans ?_
    congr 1
    refine RingHom.ext fun b => ?_
    simp
end GlobalTheory.HomDescent
