-- Prove2me | solution 1 for GlobalTheory.Published.AbVarRed.exists_cm_curve
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T17:47:41.846926+00:00
-- url     : https://prove2.me/submissions/5c03d409-940e-4e3d-9a82-1d31ade1d366

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_b9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapSmulOfIsHausdorff
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_4b.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeSchemeOver
import Definitions.hex_a7.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsStandardSmoothOfRelativeDimensionAwayJacobian
import Definitions.hex_f6.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsVariableChangeEisensteinCurve
import Definitions.hex_55.hex_71.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsValuationSubringDominatingSubring
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Theorems.hex_df.hex_9b.Thm_GlobalTheory_Published_AbVarRed_exists_isAbove
import Theorems.hex_bd.hex_14.Thm_GlobalTheory_Published_AbVarRed_hasGoodReduction_genericFibre
import Theorems.hex_9d.hex_30.Thm_GlobalTheory_Published_AbVarRed_HasGoodReduction_potential
import Theorems.hex_7d.hex_3b.Thm_GlobalTheory_Published_AbVarRed_finrank_gaussField
import Theorems.hex_e3.hex_ae.Thm_GlobalTheory_Published_AbVarRed_numberField_gaussField
import Theorems.hex_78.hex_a8.Thm_GlobalTheory_Published_AbVarRed_exists_sq_eq_neg_one
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_34.hex_af.Thm_GlobalTheory_AddLaw_Represents_of_equiv
import Theorems.hex_3e.hex_36.Thm_GlobalTheory_CMCurve_isElliptic_gaussianCurve
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_3a.hex_ad.Thm_GlobalTheory_TorusUnit_IsCharNear_residueField
import Theorems.hex_77.hex_2e.Thm_GlobalTheory_WeierstrassCurve_isAbelianScheme_schemeOver
import Theorems.hex_b7.hex_da.Thm_GlobalTheory_isAbelianScheme_pullback_obj
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Published
open AbVarRed IsLocalRing
open GlobalTheory.Published.AbVarRed
open GlobalTheory.CMCurve GlobalTheory.WeierstrassCurve
attribute [local instance] factPrimeFive
namespace GlobalTheory.Published.AbVarRed
theorem _root_.solution :
    Finite (ResidueField ℤ_[5]) ∧ ((2 : ℕ) : ResidueField ℤ_[5]) ≠ 0 ∧
    (∃ V : ValuationSubring (AlgebraicClosure ℚ_[5]), IsAbove ℤ_[5] ℚ_[5] V.toSubring) ∧
    IsSepClosure ℚ_[5] (AlgebraicClosure ℚ_[5]) ∧
    ∃ (A : Over (Sp ℚ_[5])) (_ : GrpObj A) (F : Type) (_ : Field F) (_ : NumberField F),
      IsAbelianScheme A ∧ SmoothOfRelativeDimension 1 A.hom ∧ HasCMBy A F ∧
      HasGoodReduction ℤ_[5] ℚ_[5] A ∧ HasPotentialGoodReduction ℤ_[5] ℚ_[5] A := by
  have h2 : IsUnit (2 : ℤ_[5]) := by
    rw [PadicInt.isUnit_iff]
    have h := (PadicInt.norm_natCast_eq_one_iff (p := 5) (n := 2)).2 (by norm_num)
    exact_mod_cast h
  refine ⟨Finite.of_equiv _ (PadicInt.residueField (p := 5)).symm.toEquiv, ?_, exists_isAbove _ _ _,
    inferInstance, ?_⟩
  · have := (h2.map (residue ℤ_[5])).ne_zero
    rwa [map_ofNat] at this
  obtain ⟨i, hi⟩ := exists_sq_eq_neg_one
  have := isElliptic_gaussianCurve h2
  have hG := isAbelianScheme_schemeOver _ (gaussianCurve ℤ_[5]) (gaussianCurve ℤ_[5]).isUnit_Δ inferInstance
  have hd : SmoothOfRelativeDimension 1
      ((Over.pullback (spMap (algebraMap ℤ_[5] ℚ_[5]))).obj (schemeOver (gaussianCurve ℤ_[5]))).hom :=
    (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback (IsPullback.of_hasPullback _ _)
      (smoothOfRelativeDimension_toSpec_of_isUnit _ (gaussianCurve ℤ_[5]).isUnit_Δ)
  have := numberField_gaussField
  have hg := hasGoodReduction_genericFibre ℤ_[5] ℚ_[5] _ hG
  exact ⟨_, _, FractionRing GaussianInt, inferInstance, inferInstance, isAbelianScheme_pullback_obj _ _ hG, hd,
    ⟨⟨1, hd, finrank_gaussField⟩, GaussianInt, inferInstance, inferInstance, inferInstance,
      ⟨(gaussianAct hi).pullback _⟩⟩, hg, hg.potential⟩
end GlobalTheory.Published.AbVarRed
