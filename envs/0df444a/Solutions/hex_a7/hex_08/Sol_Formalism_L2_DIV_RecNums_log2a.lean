-- Prove2me | solution 1 for Formalism.L2.DIV.RecNums.log2a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:21:45.238322+00:00
-- url     : https://prove2.me/submissions/f736f638-5263-4808-a1a3-c87c3bbd4c72

import Mathlib
import Definitions.hex_bc.hex_82.Def_Formalism_LocalToGlobal_Divisibility_Inputs
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_e5.hex_42.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefUse
import Definitions.hex_00.hex_f5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefExample
import Definitions.hex_b3.hex_1c.Def_Formalism_LocalToGlobal_IndefiniteForms_QuadraticExampleRankThreePackage
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_c7.hex_57.Def_Formalism_QuotientMetricDivisors_SixthReductionExplicit
import Definitions.hex_29.hex_6e.Def_Formalism_MirabolicMackeyTheory_MirabolicIsMackey
import Definitions.hex_72.hex_d7.Def_Formalism_DivisorInequality_BaseLevelBoundsWithCovolume
import Definitions.hex_9c.hex_95.Def_Formalism_DivisorInequality_DivisorInequalityProofs_EvenDegreeWeightBounds
import Definitions.hex_92.hex_13.Def_Formalism_BranchSandwichDivisors_ChainDenominatorCoupled
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_af.hex_8b.Def_Formalism_ThetaSupremumBounds_GaussianShiftBounds_PerEmbeddingCoupledBound
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_e5.hex_52.Def_Formalism_LocalToGlobal_Divisibility_DivisionHeightBoundStatement
import Theorems.hex_e2.hex_9b.Thm_Formalism_L2_DIV_RecNums_x_pos
import Theorems.hex_e2.hex_c7.Thm_Formalism_L2_DIV_RecNums_a_ge
import Theorems.hex_48.hex_5f.Thm_Formalism_L2_DIV_RecNums_L_ge
import Theorems.hex_d9.hex_37.Thm_Formalism_L2_DIV_RecNums_La_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
open Formalism.LatticeIndexTer (ph)
variable {J Pl : Type} [Fintype J] [Fintype Pl] [DecidableEq Pl] (R : RecNums J Pl)
open Formalism.L2.DIV.RecNums
namespace Formalism.L2.DIV.RecNums
theorem _root_.solution : 0 ≤ Real.log (2 * R.a) ∧ Real.log (2 * R.a) ≤ 2 * R.La := by
  have ha := R.a_ge
  have hx : 0 < R.x := R.x_pos
  have hb : 0 < R.b := by rw [R.p4]; exact Real.exp_pos _
  refine ⟨Real.log_nonneg (by linarith), ?_⟩
  have e1 : Real.log (2 * R.a) = Real.log 2 + (Real.log R.x + R.L) := by
    rw [Real.log_mul (by norm_num) (by linarith : (0 : ℝ) < R.a).ne', R.p5, Real.log_mul hx.ne' hb.ne', R.p4, Real.log_exp]
  rw [e1, R.La_eq]
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  have h3 := Real.log_nonneg (le_of_lt R.p1)
  have h4 := Real.log_nonneg R.p6
  have h5 := R.L_ge
  linarith
end Formalism.L2.DIV.RecNums
