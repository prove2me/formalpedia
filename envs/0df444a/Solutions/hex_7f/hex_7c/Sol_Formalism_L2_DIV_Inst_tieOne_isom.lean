-- Prove2me | solution 1 for Formalism.L2.DIV.Inst.tieOne_isom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:21:19.024727+00:00
-- url     : https://prove2.me/submissions/2708ced3-c754-4470-a34c-c1be381de74d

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
import Theorems.hex_59.hex_96.Thm_Formalism_L2_DIV_ChainTie_col_isom
import Theorems.hex_7a.hex_f6.Thm_Formalism_L2_DIV_Inst_chOne_isom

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
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.Inst
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.L2.Indef.Examples₂ Formalism.L2.DIV
open Formalism.LatticeIndexTer (ph)
namespace Formalism.L2.DIV.Inst
theorem _root_.solution (v0 : InfinitePlace K3) (v : InfinitePlace K3) (x : Fin ((chOne v0).c 0) → K3) :
    (ptQ 0 (fun _ => 1) 1 1).S₁.ipAt (ptQ 0 (fun _ => 1) 1 1).hS₁ v
        ((ptQ 0 (fun _ => 1) 1 1).col ((tieOne v0).coF 0 (Nat.zero_le _) x))
        ((ptQ 0 (fun _ => 1) 1 1).col ((tieOne v0).coF 0 (Nat.zero_le _) x)) =
      famIpAt ((ptQ 0 (fun _ => 1) 1 1).F 0) ((ptQ 0 (fun _ => 1) 1 1).hF 0) v ((tieOne v0).coF 0 (Nat.zero_le _) x)
        ((tieOne v0).coF 0 (Nat.zero_le _) x) := (tieOne v0).col_isom (chOne_isom v0) v x
end Formalism.L2.DIV.Inst
