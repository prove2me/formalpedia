-- Prove2me | solution 1 for Formalism.L2.DIV.HtNums.hPn_le_hA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:33:04.150404+00:00
-- url     : https://prove2.me/submissions/fe5325fe-0744-4ed6-8aaa-31a91d7ce7a8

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
import Theorems.hex_ba.hex_87.Thm_Formalism_L2_DIV_RecNums_La_nonneg
import Theorems.hex_94.hex_30.Thm_Formalism_L2_DIV_RecNums_L_le_La
import Theorems.hex_a7.hex_08.Thm_Formalism_L2_DIV_RecNums_log2a
import Theorems.hex_67.hex_69.Thm_Formalism_BranchingDeterminantCap_stepDiiiRecord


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
namespace Formalism.L2.DIV
namespace HtNums
theorem _root_.solution {R : RecNums J Pl} {Emb : Type} [Fintype Emb] (H : HtNums R Emb) : H.hPn ≤ R.hA :=
  Formalism.BranchingDeterminantCap.stepDiiiRecord Pl R.TT H.hPn R.logT H.ev R.aT H.bT H.nτ H.lam1 H.D0 H.D1 H.logc H.logxi
    R.a R.La R.L R.m R.f R.k R.Nn R.S R.η R.b' H.CT H.Cev R.Ch H.t1 H.t2 H.t3 H.t4 H.t5 H.t6 H.t7 H.t8 H.t9
    H.t10.1 H.t10.2.1 H.t10.2.2 R.L_le_La R.La_nonneg R.log2a.1 R.log2a.2 R.p14 (by linarith [R.p17, R.p16])
    (by linarith [R.p16]) R.p18 R.p20 R.p34 R.p13 H.t11.1 H.t11.2 H.k1
end HtNums
end Formalism.L2.DIV
