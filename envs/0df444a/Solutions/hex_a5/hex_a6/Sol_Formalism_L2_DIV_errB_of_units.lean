-- Prove2me | solution 1 for Formalism.L2.DIV.errB_of_units
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:24:11.820006+00:00
-- url     : https://prove2.me/submissions/8dbfbbab-5401-4ed9-a957-60d3b41a618c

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
import Theorems.hex_c9.hex_cc.Thm_Formalism_L2_DIV_RecNums_unit_nonneg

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
variable {K : Type} [Field K] [NumberField K] [StarRing K]
  {Bs : DefBase K} {Df0 Df1 : DefSide Bs} {Dc : DefCols Df1} {Sp : SPer Dc} {N : IndefNum Bs}
namespace Formalism.L2.DIV
theorem _root_.solution {Pl : Type} [Fintype Pl] [DecidableEq Pl] (Z : IndefScale Bs) (C CH : ℝ) (R : RecNums Bs.J Pl)
    (LG E3 : ℝ) (E2 : Bs.J → ℝ) (c3 cG c2 cE : ℝ) (hC : 0 ≤ C)
    (hE1 : Z.E1u ≤ R.x ^ R.eps * (R.B0 + R.Nc)) (hl3 : C * Z.l3u ≤ c3 * (R.x ^ R.eps * (R.B0 + R.Nc)))
    (hLG : LG ≤ cG * (R.m * (R.x ^ R.eps * (R.B0 + R.Nc)))) (hE2 : ∀ j, E2 j ≤ c2 * (R.x ^ R.eps * (R.B0 + R.Nc)))
    (hE3 : E3 ≤ cE * (R.m * (R.x ^ R.eps * (R.B0 + R.Nc)))) (hce : c3 + cG + C + c2 + cE ≤ R.ce) :
    R.m * (C * Z.l3u) + LG + (∑ j, ((Z.num C CH).E1 j + E2 j)) + E3 ≤ R.errB := by
  have hU := R.unit_nonneg
  have hm : 0 ≤ R.m := by linarith [R.p14]
  have hmU : 0 ≤ R.m * (R.x ^ R.eps * (R.B0 + R.Nc)) := mul_nonneg hm hU
  show R.m * (C * Z.l3u) + LG + (∑ j, (C * Z.E1u + E2 j)) + E3 ≤ R.ce * R.m * (R.x ^ R.eps * (R.B0 + R.Nc))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, R.p12]
  have hE2s : ∑ j, E2 j ≤ ∑ _j : Bs.J, c2 * (R.x ^ R.eps * (R.B0 + R.Nc)) := Finset.sum_le_sum fun j _ => hE2 j
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, R.p12] at hE2s
  have a1 : R.m * (C * Z.l3u) ≤ R.m * (c3 * (R.x ^ R.eps * (R.B0 + R.Nc))) := mul_le_mul_of_nonneg_left hl3 hm
  have a2 : R.m * (C * Z.E1u) ≤ R.m * (C * (R.x ^ R.eps * (R.B0 + R.Nc))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE1 hC) hm
  have a3 : (c3 + cG + C + c2 + cE) * (R.m * (R.x ^ R.eps * (R.B0 + R.Nc))) ≤
      R.ce * (R.m * (R.x ^ R.eps * (R.B0 + R.Nc))) :=
    mul_le_mul_of_nonneg_right hce hmU
  linarith
end Formalism.L2.DIV
