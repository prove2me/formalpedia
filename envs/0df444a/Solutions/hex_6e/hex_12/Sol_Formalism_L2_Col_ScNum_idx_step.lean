-- Prove2me | solution 1 for Formalism.L2.Col.ScNum.idx_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T05:42:34.25407+00:00
-- url     : https://prove2.me/submissions/995d8248-78af-4e15-8092-d2c6f3bffc68

import Mathlib
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_eb.hex_6b.Def_Formalism_LocalToGlobal_Columns_AlgebraMapMemMaximalIdealPowIff
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_36.hex_3b.Def_Formalism_LocalToGlobal_Columns_DiamondPreservesRamified
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
import Definitions.hex_3b.hex_b5.Def_Formalism_LocalToGlobal_Columns_RowFormsRat
import Definitions.hex_ad.hex_77.Def_Formalism_LocalToGlobal_Columns_RowFormsSym
import Definitions.hex_12.hex_d6.Def_Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
import Definitions.hex_c4.hex_1b.Def_Formalism_LocalToGlobal_Columns_SummandSlopeAtDecoratedLattice
import Definitions.hex_d2.hex_3a.Def_Formalism_LocalToGlobal_Columns_BrzoPairAtZeroRight
import Definitions.hex_f9.hex_bc.Def_Formalism_SizeWindowBrackets_Chain2aCoreNoAnalytic
import Definitions.hex_14.hex_05.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_SecondStepGluing
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_62.hex_f4.Def_Formalism_FormalDegreeBessel_StatementDS
import Definitions.hex_60.hex_5f.Def_Formalism_FormalDegreeBessel_FdegFactorial
import Definitions.hex_3b.hex_d3.Def_Formalism_LocalToGlobal_Columns_ReferenceActionRationalLevels

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
namespace Formalism.L2.Col
namespace ScNum
theorem _root_.solution {X : Fields} {Pr : Primes X} (R : Ranks) (n : ScNum) (h : n.GSizeCY Pr) :
    (X.f : ℝ) * ((R.m : ℝ) * (2 * R.k + R.m - 1) / 2) * Real.log ((Pr.g 0 : ℝ) * Pr.g 1) ≤
      3 * n.CY * X.f * R.m * R.k * n.sc.L := by
  have hg : ∀ i, 0 ≤ Real.log (Pr.g i : ℝ) := fun i => Real.log_natCast_nonneg _
  have hlog : Real.log ((Pr.g 0 : ℝ) * Pr.g 1) ≤ Real.log (Pr.g 0 : ℝ) + Real.log (Pr.g 1 : ℝ) := by
    by_cases h0 : (Pr.g 0 : ℝ) = 0
    · rw [h0, zero_mul, Real.log_zero]; linarith [hg 0, hg 1]
    by_cases h1 : (Pr.g 1 : ℝ) = 0
    · rw [h1, mul_zero, Real.log_zero]; linarith [hg 0, hg 1]
    rw [Real.log_mul h0 h1]
  have hL : Real.log ((Pr.g 0 : ℝ) * Pr.g 1) ≤ 2 * (n.CY * n.sc.L) := by linarith [h 0, h 1]
  have hL0 : 0 ≤ Real.log ((Pr.g 0 : ℝ) * Pr.g 1) := by
    have := Real.log_natCast_nonneg (Pr.g 0 * Pr.g 1)
    push_cast at this
    exact this
  have hk : (R.m : ℝ) + 3 ≤ R.k := by exact_mod_cast R.m_add_three_le_k
  have hm : (2 : ℝ) ≤ R.m := by exact_mod_cast R.two_le_m
  have hc : (R.m : ℝ) * (2 * R.k + R.m - 1) / 2 ≤ 3 * R.m * R.k / 2 := by nlinarith
  have hc0 : 0 ≤ (R.m : ℝ) * (2 * R.k + R.m - 1) / 2 := by nlinarith
  have hf : (0 : ℝ) ≤ X.f := Nat.cast_nonneg _
  calc (X.f : ℝ) * ((R.m : ℝ) * (2 * R.k + R.m - 1) / 2) * Real.log ((Pr.g 0 : ℝ) * Pr.g 1)
      ≤ (X.f : ℝ) * (3 * R.m * R.k / 2) * (2 * (n.CY * n.sc.L)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hc hf) hL hL0 (by positivity)
    _ = 3 * n.CY * X.f * R.m * R.k * n.sc.L := by ring
end ScNum
end Formalism.L2.Col
