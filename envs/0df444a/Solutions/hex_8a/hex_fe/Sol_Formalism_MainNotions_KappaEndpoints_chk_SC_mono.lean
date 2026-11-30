-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.chk_SC_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:25:30.055488+00:00
-- url     : https://prove2.me/submissions/ed9953f8-4653-487c-be6d-7be233e26e1c

import Definitions.hex_eb.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdentityCellAdmissibleOfNormalisation
import Definitions.hex_2d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeIndexAndWeightTheory
import Definitions.hex_52.hex_68.Def_Formalism_FlagUnipotentLattices_AutBoundOfMinkowskiBound
import Definitions.hex_a3.hex_a0.Def_Formalism_FlagUnipotentLattices_LiftFixesBaseVector
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_b9.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_HypothesesNumericalConsequences
import Definitions.hex_4b.hex_9a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_Minkowski
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Definitions.hex_08.hex_8d.Def_Formalism_FlagUnipotentLattices_IdealCountLeWAsm
import Definitions.hex_51.hex_51.Def_Formalism_FlagUnipotentLattices_IotaCountFullAsm
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_b0.hex_9b.Def_Formalism_FlagUnipotentLattices_GramSubmersionSplit
import Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory
open scoped ENNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.KappaEndpoints
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.KappaEndpoints
theorem _root_.solution (C Cb A b NT de X : ℝ) (m f k s : ℕ) (hC : 0 ≤ C) (hCA : C ≤ A) (hCbA : Cb ≤ A) (hb : 1 ≤ b)
    (hd : 1 ≤ de * NT) (hf : 1 ≤ f) (hX : 0 ≤ X) :
    C ^ (s * k * f) * Hb b C m f ^ C * X * (de * NT) ^ (Cb * s + Cb * Real.log f) ≤
      A ^ (s * k * f) * Hb b A m f ^ A * X * (de * NT) ^ (A * s + A * Real.log f) := by
  have hb0 : 0 ≤ b := by linarith
  have hA : 0 ≤ A := le_trans hC hCA
  have hlf : 0 ≤ Real.log f := Real.log_nonneg (by exact_mod_cast hf)
  have h1 : C ^ (s * k * f) ≤ A ^ (s * k * f) := pow_le_pow_left₀ hC hCA _
  have h2 : Hb b C m f ^ C ≤ Hb b A m f ^ A := by
    unfold Hb
    rw [← Real.rpow_mul hb0, ← Real.rpow_mul hb0]
    refine Real.rpow_le_rpow_of_exponent_le hb ?_
    have e0 : 0 ≤ (m : ℝ) ^ 2 * f := by positivity
    have e1 : C * C ≤ A * A := mul_le_mul hCA hCA hC hA
    calc C * (m : ℝ) ^ 2 * f * C = (C * C) * ((m : ℝ) ^ 2 * f) := by ring
      _ ≤ (A * A) * ((m : ℝ) ^ 2 * f) := mul_le_mul_of_nonneg_right e1 e0
      _ = A * (m : ℝ) ^ 2 * f * A := by ring
  have h3 : (de * NT) ^ (Cb * s + Cb * Real.log f) ≤ (de * NT) ^ (A * s + A * Real.log f) := by
    refine Real.rpow_le_rpow_of_exponent_le hd ?_
    have : Cb * ((s : ℝ) + Real.log f) ≤ A * ((s : ℝ) + Real.log f) :=
      mul_le_mul_of_nonneg_right hCbA (by positivity)
    linarith
  have p1 : 0 ≤ Hb b C m f ^ C := Real.rpow_nonneg (Real.rpow_nonneg hb0 _) _
  have p2 : 0 ≤ (de * NT) ^ (Cb * s + Cb * Real.log f) := Real.rpow_nonneg (by linarith) _
  have p3 : 0 ≤ A ^ (s * k * f) := pow_nonneg hA _
  have p4 : 0 ≤ Hb b A m f ^ A := Real.rpow_nonneg (Real.rpow_nonneg hb0 _) _
  exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 p1 p3) hX) h3 p2
    (mul_nonneg (mul_nonneg p3 p4) hX)
end Formalism.MainNotions.KappaEndpoints
