-- Prove2me | solution 1 for GlobalTheory.HomDescent.exists_fg_isMonHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:57:48.638907+00:00
-- url     : https://prove2.me/submissions/1e32b181-1678-4653-8a12-1e04680e1b81

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLinearOfIsMonHom
import Definitions.hex_0f.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SpecialisationNumberFieldAndCountableValues
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MorphismsSpreadOutToFgSubalgebra
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_be.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolCountableAndTangentExt
import Theorems.hex_0f.hex_4a.Thm_GlobalTheory_HomDescent_isGrpPullback_bcMap
import Theorems.hex_ea.hex_00.Thm_GlobalTheory_ExtUnique_isMonHom_of_isGrpPullback
import Theorems.hex_ff.hex_68.Thm_GlobalTheory_ExtUnique_isSchemeTheoreticallyDominant_spec_of_injective
import Theorems.hex_53.hex_20.Thm_GlobalTheory_Spread_exists_fg_comp_eq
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
open GlobalTheory GlobalTheory.HomDescent
open GlobalTheory.Spread
variable {k : Type} [CommRing k] {C : Type} [CommRing C] [Algebra k C] {A A' : Over (Sp k)} [GrpObj A] [GrpObj A']
namespace GlobalTheory.HomDescent
theorem _root_.solution [QuasiCompact A.hom] [QuasiSeparated A.hom] [Flat A.hom]
    [LocallyOfFinitePresentation A'.hom] [IsSeparated A'.hom]
    (f : (Over.pullback (spMap (algebraMap k C))).obj A ⟶ (Over.pullback (spMap (algebraMap k C))).obj A')
    [IsMonHom f] :
    ∃ (R : Subalgebra k C)
      (g : (Over.pullback (spMap (algebraMap k R))).obj A ⟶ (Over.pullback (spMap (algebraMap k R))).obj A'),
      R.FG ∧ IsMonHom g ∧ bcMap A.hom R.val ≫ g.left ≫ pullback.fst _ _ = f.left ≫ pullback.fst _ _ := by
  have hfw : f.left ≫ pullback.snd _ _ = pullback.snd _ _ := Over.w f
  obtain ⟨R, ψ, hR, hψ, hψf⟩ := exists_fg_comp_eq A.hom A'.hom (f.left ≫ pullback.fst _ _) (by
    rw [Category.assoc, pullback.condition, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ _) hfw)
  let fR : (Over.pullback (spMap (algebraMap k R))).obj A ⟶ (Over.pullback (spMap (algebraMap k R))).obj A' :=
    Over.homMk (pullback.lift ψ (pullback.snd _ _) (hψ.trans pullback.condition)) (pullback.lift_snd _ _ _)
  have hfR : fR.left ≫ pullback.fst _ _ = ψ := pullback.lift_fst _ _ _
  have hfR' : fR.left ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  have hm : IsMonHom fR := by
    have := ExtUnique.isSchemeTheoreticallyDominant_spec_of_injective (CommRingCat.ofHom R.val.toRingHom)
      Subtype.val_injective
    have : Flat ((Over.pullback (spMap (algebraMap k R))).obj A).hom :=
      inferInstanceAs (Flat (pullback.snd _ _))
    have : IsSeparated ((Over.pullback (spMap (algebraMap k R))).obj A').hom :=
      inferInstanceAs (IsSeparated (pullback.snd _ _))
    refine ExtUnique.isMonHom_of_isGrpPullback (isGrpPullback_bcMap A R.val) (isGrpPullback_bcMap A' R.val)
      f fR ?_
    apply pullback.hom_ext
    · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      erw [bcMap_fst, hfR, hψf]
    · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      have a₁ := congrArg (f.left ≫ ·) (bcMap_snd A'.hom R.val)
      have a₂ := congrArg (bcMap A.hom R.val ≫ ·) hfR'
      have a₃ := congrArg (· ≫ spMap R.val.toRingHom) hfw
      exact a₁.trans ((Category.assoc _ _ _).symm.trans
        (a₃.trans ((bcMap_snd A.hom R.val).symm.trans a₂.symm)))
  exact ⟨R, fR, hR, hm, (congrArg (_ ≫ ·) hfR).trans hψf⟩
end GlobalTheory.HomDescent
