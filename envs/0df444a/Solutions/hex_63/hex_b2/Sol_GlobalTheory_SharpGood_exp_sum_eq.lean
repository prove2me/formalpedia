-- Prove2me | solution 1 for GlobalTheory.SharpGood.exp_sum_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:34:49.065166+00:00
-- url     : https://prove2.me/submissions/a3302105-4a1e-4339-8689-2f643065560a

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_b5.hex_71.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GoodThetaClassOfLatticeFamiliesStatement
import Definitions.hex_c7.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_E8SharpClassPrimitiveIsoClosedStatement
import Definitions.hex_fa.hex_84.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPeriodsEighthPowerEvenUnimodularBundleStatement
import Definitions.hex_1f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EighthPowerThetaObjectOfUniformisationStatement
import Definitions.hex_80.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TransportThetaLevelUniformisationCoordinates
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_BijectiveTensorOmegaStd
import Definitions.hex_c9.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsOpenPosDefOfContinuous
import Definitions.hex_27.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsGoodThetaComplexClassE8Sharp
import Theorems.hex_10.hex_30.Thm_GlobalTheory_SharpGood_zpow_finset_sum
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr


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
open GlobalTheory GlobalTheory.SharpGood
namespace GlobalTheory.SharpGood
theorem _root_.solution (k : ℕ) (ζ : ℂ) (hζ : ζ ≠ 0) (G p q : Fin 8 → Fin 8 → ℤ)
    (hpq : ∀ u v, Complex.exp (-(2 * Real.pi * Complex.I) * (p u v : ℂ) / k) = ζ ^ q u v) :
    Complex.exp (-(2 * Real.pi * Complex.I) * ((∑ u, ∑ v, G u v * p u v : ℤ) : ℂ) / k)
      = ζ ^ (∑ u, ∑ v, G u v * q u v) := by
  have h1 : ∀ n : ℤ, Complex.exp (-(2 * Real.pi * Complex.I) * (n : ℂ) / k)
      = Complex.exp (-(2 * Real.pi * Complex.I) / k) ^ n := by
    intro n
    rw [← Complex.exp_int_mul]; congr 1; ring
  rw [h1, zpow_finset_sum _ (Complex.exp_ne_zero _), zpow_finset_sum _ hζ]
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [zpow_finset_sum _ (Complex.exp_ne_zero _), zpow_finset_sum _ hζ]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [mul_comm (G u v), mul_comm (G u v), zpow_mul, zpow_mul, ← h1, hpq]
end GlobalTheory.SharpGood
