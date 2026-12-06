-- Prove2me | solution 1 for GlobalTheory.RowReal.WeightsX.psiPar_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:46:08.82165+00:00
-- url     : https://prove2.me/submissions/f1e5d881-dadd-4001-8275-3f90ee67f6cf

import Mathlib
import Definitions.hex_b5.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeasurePreservingMulRight
import Definitions.hex_b0.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqBotOrTopOfTensor
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_a2.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChiGridHighestWeightEqCompactChainParameter
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries GlobalTheory.ChiGrid GlobalTheory.RowReal
open Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory GlobalTheory.RowReal GlobalTheory.RowReal.WeightsX
open GlobalTheory.SignedHC
namespace GlobalTheory.RowReal.WeightsX
theorem _root_.solution (D : D7) (C : ℝ) (τ : D.what₂.Tau) : (rowEntries D C τ).psiPar =
    (num D C τ).a 0 :: ((List.finRange D.R.m).flatMap (fun i : Fin D.R.m =>
      GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries.block (((num D C τ).cen ((i : ℕ) + 1) : ℤ) : ℚ) (sLen D - 1) ++ [(num D C τ).a ((i : ℕ) + 1)]) ++
      (List.finRange (D.R.k - 1)).map fun i : Fin (D.R.k - 1) => (num D C τ).vHalf ((i : ℕ) + 2)) := rfl
end GlobalTheory.RowReal.WeightsX
