-- Prove2me | solution 1 for GlobalTheory.PelGood.exp_eq_zpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:30:24.919928+00:00
-- url     : https://prove2.me/submissions/217786ba-8cbb-4d0d-9e39-723159199d5e

import Mathlib
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_b5.hex_71.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GoodThetaClassOfLatticeFamiliesStatement
import Definitions.hex_80.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TransportThetaLevelUniformisationCoordinates
import Definitions.hex_67.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ImAdjointOfSpan
import Definitions.hex_0b.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FiniteMarkedDataInGenus
import Definitions.hex_f0.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsPELObjectOfPrimitivePeriodMapUniformisedStatement
import Definitions.hex_94.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPeriodsComplexPELObjectStatement
import Definitions.hex_f0.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PelObjectClassPrimAndIsoClosed
import Definitions.hex_f9.hex_96.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsTypeFnOfRank
import Definitions.hex_9f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPeriodDomainParam
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_d5.hex_77.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsGoodThetaComplexClassUnitaryFullLevel
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi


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
open GlobalTheory GlobalTheory.PelGood
namespace GlobalTheory.PelGood
theorem _root_.solution (k : ℕ) (hk : 0 < k) (m ν s : ℤ) (h : (k : ℤ) ∣ m - ν * s) :
    Complex.exp (-(2 * Real.pi * Complex.I) * (m : ℂ) / (k : ℂ)) =
      Complex.exp (-(2 * Real.pi * Complex.I) * (ν : ℂ) / k) ^ s := by
  obtain ⟨c, hc⟩ := h
  have hm : m = ν * s + k * c := by linarith
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [← Complex.exp_int_mul, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-c, ?_⟩
  rw [hm]
  push_cast
  field_simp
  ring
end GlobalTheory.PelGood
