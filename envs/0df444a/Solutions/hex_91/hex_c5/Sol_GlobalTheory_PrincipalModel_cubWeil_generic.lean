-- Prove2me | solution 1 for GlobalTheory.PrincipalModel.cubWeil_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:54:03.586781+00:00
-- url     : https://prove2.me/submissions/805f6d6a-f046-46e0-a0ae-93da62bd806a

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_04.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIntermediateFieldOfPowEqOne
import Definitions.hex_2d.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubWeilOneLeft
import Definitions.hex_36.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubWeilOfGen
import Definitions.hex_cc.hex_68.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_OverPointsExtOfInjective
import Definitions.hex_f7.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EqOneOfPowEqOneOfLocalHom
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_11.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionEqOneOfTranslDiffTrivialModel
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_32.hex_95.Thm_GlobalTheory_UU_CubWeil_pow_eq_one
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_c9.hex_67.Thm_GlobalTheory_UU_KerPair_cubWeil_of_gen
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_7f.hex_54.Thm_GlobalTheory_UU_TorusCompat_unique
import Theorems.hex_d1.hex_c1.Thm_GlobalTheory_UU_existsUnique_cubWeil
import Theorems.hex_09.hex_42.Thm_GlobalTheory_UU_unit_eq_one_of_localHom
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_27.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_unique
import Theorems.hex_c3.hex_35.Thm_GlobalTheory_over_points_ext_of_injective
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ZM
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PrincipalModel
open GlobalTheory.UU GlobalTheory.AbLaw
namespace GlobalTheory.PrincipalModel
theorem _root_.solution (hG : GlobalFnsSt) {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A]
    (hA : IsAbelianScheme A) {L : RigLB A} (c : CubicalStr A L) {O F k : Type} [CommRing O] [IsDomain O]
    [ValuationRing O] [Field F] [Algebra O F] [IsFractionRing O F] [Field k] (g : O →+* k) [IsLocalHom g]
    {p : Sp O ⟶ S} {n : ℕ} (hn : IsUnit (n : O)) (X : Over.mk p ⟶ A) (hX : X ^ n = 1)
    {pk : Sp k ⟶ S} (ρk : Over.mk pk ⟶ Over.mk p) (hk : ρk.left = spMap g)
    {pF : Sp F ⟶ S} (ρF : Over.mk pF ⟶ Over.mk p) (hF : ρF.left = spMap (algebraMap O F))
    (ht : Triv (translDiff A L.L (ρk ≫ X))) (y : Over.mk pF ⟶ A) (hy : y ^ n = 1) :
    CubWeil c n (ρF ≫ X) y 1 := by
  have := hA.proper
  have hE : ValuativeCriterion.Existence A.hom := by
    have h : UniversallyClosed A.hom := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at h
    exact h.1
  have w : y.left ≫ A.hom = spMap (algebraMap O F) ≫ p := (Over.w y).trans ((Over.w ρF).symm.trans (by rw [hF]; rfl))
  obtain ⟨l, hl₁, hl₂⟩ := (hE { R := O, K := F, commSq := ⟨w⟩, .. }).exists_lift
  let Y : Over.mk p ⟶ A := Over.homMk l hl₂
  have hYy : ρF ≫ Y = y := Over.OverMorphism.ext ((congrArg (· ≫ l) hF).trans hl₁)
  have hY : Y ^ n = 1 := by
    refine over_points_ext_of_injective S A O F _ (IsFractionRing.injective O F) p _ _ ?_
    have e : ρF ≫ Y ^ n = ρF ≫ 1 := by rw [MonObj.comp_pow, hYy, hy, MonObj.comp_one]
    have e' : ρF.left ≫ (Y ^ n).left = ρF.left ≫ (1 : Over.mk p ⟶ A).left := congrArg (fun q => q.left) e
    rw [hF] at e'
    exact e'
  obtain ⟨ζ, hζ, -⟩ := existsUnique_cubWeil c hX hY
  have h₁ := hζ.comp ρk
  have h₂ := KerPair.cubWeil_of_gen hG S A hA L c n _ _ _ h₁.1 h₁.2.1 ht
  have h₃ := h₁.unique h₂
  rw [hk] at h₃
  have h₄ : ζ = 1 := unit_eq_one_of_localHom g hn hζ.pow_eq_one h₃
  have h₅ := hζ.comp ρF
  rwa [h₄, map_one, hYy] at h₅
end GlobalTheory.PrincipalModel
