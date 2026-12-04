-- Prove2me | solution 1 for PositivityTheory.HtPt.Ce.torus_tan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:14:41.768151+00:00
-- url     : https://prove2.me/submissions/6ef34fdf-4b56-4e91-a581-8e1a6dfb6cbd

import Definitions.hex_4d.hex_29.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Comp1PointPowerExpand
import Definitions.hex_05.hex_8a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLieBc
import Definitions.hex_5b.hex_32.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModelStatement
import Definitions.hex_cc.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartJetTrD
import Definitions.hex_0f.hex_30.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBMapPf
import Definitions.hex_7e.hex_fe.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdLB
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_89.hex_97.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CdLocal
import Definitions.hex_10.hex_74.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CdUniv
import Definitions.hex_28.hex_38.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbFrob
import Definitions.hex_fa.hex_fc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLieLieModel
import Mathlib
import Definitions.hex_8c.hex_dd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_GtPtsVal
import Definitions.hex_e6.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_FnOfComp
import Definitions.hex_6d.hex_da.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueCharacterOfMul
import Definitions.hex_1f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullUUnitsCompatGeneric
import Definitions.hex_54.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_NonzeroLocus
import Definitions.hex_c8.hex_89.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdIso
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_93.hex_16.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_GeneratorPullback_PullAlong
import Definitions.hex_7f.hex_2e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_IsPullbackWhisker
import Theorems.hex_15.hex_f1.Thm_PositivityTheory_HtPt_Ce_first_eq_zero
import Theorems.hex_aa.hex_02.Thm_PositivityTheory_HtPt_Ce_units_trTo_surj
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_d7.hex_0b.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_homAt_comp
import Theorems.hex_8d.hex_d2.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_jet_hom_ext
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_9e.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_TorusModel_charVal_zero
import Theorems.hex_f2.hex_bb.Thm_GlobalTheory_Diag_charVal_mul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ce
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.MainNotions.ModuliIntegralCharts.H1.GermD GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TorusModel
namespace PositivityTheory.HtPt.Ce
theorem _root_.solution : ∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (hp : 1 ≤ p) (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (y₁ : overAt (𝟙 (Sp k)) (Jet k Unit 1) ⟶ splitTorus (Sp k) X), homAt (𝟙 (Sp k)) (jetAug : Jet k Unit 1 →ₐ[k] k) ≫ y₁ = 1 → ∃ y : overAt (𝟙 (Sp k)) (Jet k Unit p) ⟶ splitTorus (Sp k) X, homAt (𝟙 (Sp k)) (jetAug : Jet k Unit p →ₐ[k] k) ≫ y = 1 ∧ homAt (𝟙 (Sp k)) (toFirst k p hp) ≫ y = y₁ ∧ (y ^ p = 1 → y₁ = 1) := by
  intro k _ p _ _ hp X _ _ _ y₁ h₁
  let u₁ : Multiplicative X →* (Jet k Unit 1)ˣ :=
    MonoidHom.toHomUnits { toFun := fun χ => charVal y₁ χ.toAdd, map_one' := charVal_zero _
                           map_mul' := fun a b => charVal_add _ _ _ }
  obtain ⟨v, hv⟩ := Module.projective_lifting_property
    (MonoidHom.toAdditive (Units.map (trTo k Unit hp : Jet k Unit p →* Jet k Unit 1))).toIntLinearMap
    (MonoidHom.toAdditiveRight u₁).toIntLinearMap (units_trTo_surj p hp)
  obtain ⟨y, hy⟩ := exists_charVal (X := X) (spMap (algebraMap k (Jet k Unit p)) ≫ 𝟙 (Sp k))
    (AddMonoidHom.toMultiplicativeLeft v.toAddMonoidHom)
  have e : homAt (𝟙 (Sp k)) (toFirst k p hp) ≫ y = y₁ := charVal_ext fun χ => by
    rw [charVal_comp (toFirst k p hp : Jet k Unit p →+* Jet k Unit 1) y _ rfl, hy]
    exact congrArg (fun q => (Additive.toMul q).val) (LinearMap.congr_fun hv χ)
  refine ⟨y, ?_, e, fun h => ?_⟩
  · have : (jetAug : Jet k Unit p →ₐ[k] k) = (jetAug : Jet k Unit 1 →ₐ[k] k).comp (toFirst k p hp) :=
      jet_hom_ext fun _ => rfl
    rw [this, ← homAt_comp, Category.assoc, e, h₁]
  · refine charVal_ext fun χ => ?_
    rw [← e, charVal_comp (toFirst k p hp : Jet k Unit p →+* Jet k Unit 1) y _ rfl, charVal_one]
    have hpw : ∀ n : ℕ, charVal (y ^ n) χ = charVal y χ ^ n := fun n => by
      induction n with
      | zero => rw [pow_zero y, charVal_one]; exact (pow_zero _).symm
      | succ n ih => rw [pow_succ y n, pow_succ _ n, charVal_mul, ih]
    have h1 : charVal y χ ^ p = 1 := by rw [← hpw, h, charVal_one]
    have : Nontrivial (Jet k Unit p) := (jetAug : Jet k Unit p →ₐ[k] k).toRingHom.domain_nontrivial
    have : CharP (Jet k Unit p) p := charP_of_injective_algebraMap (algebraMap k _).injective p
    have h2 := first_eq_zero p hp (charVal y χ - 1) (by rw [sub_pow_char, h1, one_pow, sub_self])
    rw [map_sub, map_one, sub_eq_zero] at h2
    exact h2
end PositivityTheory.HtPt.Ce
