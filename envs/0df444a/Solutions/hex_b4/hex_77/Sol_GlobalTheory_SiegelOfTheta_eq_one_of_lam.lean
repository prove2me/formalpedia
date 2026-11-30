-- Prove2me | solution 1 for GlobalTheory.SiegelOfTheta.eq_one_of_lam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:47:33.249525+00:00
-- url     : https://prove2.me/submissions/484df717-d4e7-41df-9112-f6a557ad37c4

import Mathlib
import Definitions.hex_e3.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsSeparatedOfIsQProjOver
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_bd.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfLocalOnBase
import Definitions.hex_9c.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_MulPullOfCubeOfSymm
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_af.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsCommVOfLe
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_08.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenMovePow
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_60.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RigidifiedOfChart
import Definitions.hex_13.hex_de.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SymplecticFormBasisChange
import Theorems.hex_25.hex_45.Thm_GlobalTheory_SiegelOfTheta_translDiff_local
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB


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
open GlobalTheory GlobalTheory.SiegelOfTheta
open GlobalTheory.CechPic
variable {S : Scheme.{0}}
namespace GlobalTheory.SiegelOfTheta
theorem _root_.solution (P : Out.PolAV S) [IsCommMonObj P.A] (T : Over S) (x : T ⟶ P.A)
    (h : ∃ t : ((abelian₂ P.A P.L).pull (lift (snd P.A T ≫ x) (fst P.A T)).left).Gen, t.IsGen) : x = 1 := by
  have h₀ := (cls_eq_zero_iff (pull_isLB (isLB_lam P.isLB) _)).2 h
  rw [cls_pull (isLB_lam P.isLB)] at h₀
  have loc : ∀ (T' : Over S) (u : T' ⟶ T),
      pull (lift (fst T' P.A ≫ u ≫ x) (snd T' P.A)).left (cls _ (isLB_lam P.isLB)) = 0 := fun T' u => by
    have e₁ := congrArg (pull (lift (snd T' P.A) (fst T' P.A ≫ u)).left) h₀
    rwa [map_zero, ← pull_comp, ← Over.comp_left, comp_lift, lift_fst, lift_snd_assoc, Category.assoc] at e₁
  have aff : ∀ (R : CommRingCat.{0}) (f : Spec R ⟶ T.left), f ≫ x.left = f ≫ (1 : T ⟶ P.A).left := fun R f => by
    let u : Over.mk (f ≫ T.hom) ⟶ T := Over.homMk f rfl
    have key := P.ktriv R (f ≫ T.hom) (u ≫ x) (translDiff_local P.isLB P.rigid (u ≫ x) (loc _ u))
    have key' : u ≫ x = u ≫ 1 := key.trans (MonObj.comp_one u).symm
    exact congrArg CommaMorphism.left key'
  exact Over.OverMorphism.ext (T.left.affineOpenCover.openCover.hom_ext _ _ fun i => aff _ _)
end GlobalTheory.SiegelOfTheta
