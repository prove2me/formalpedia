-- Prove2me | solution 1 for GlobalTheory.T.breuilKisinDescent_finite_free_invertPrime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T09:37:48.651448+00:00
-- url     : https://prove2.me/submissions/ac99c8d1-05cd-42df-9786-7166ce22e703

import Mathlib
import Definitions.hex_cb.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinDescentFiniteFreeInvertPrime
import Definitions.hex_93.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImagePolynomialAction
import Definitions.hex_35.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinDescentFiniteFreeInvertPrimeStatement
import Theorems.hex_75.hex_5b.Thm_GlobalTheory_ZFin_finiteFree_and_localisation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K] [IsUnitBall O K] (l e a : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a] (η H : ℕ) (D : BKDat O K l e a ι η H), GlobalTheory.IndefiniteRowSideFullHecke.ImagePolynomialAction.FiniteFree D ∧ GlobalTheory.IndefiniteRowSideFullHecke.ImagePolynomialAction.Localisation D := by
  first | exact @GlobalTheory.ZFin.finiteFree_and_localisation | exact GlobalTheory.ZFin.finiteFree_and_localisation | (intros; apply GlobalTheory.ZFin.finiteFree_and_localisation <;> assumption)
end _root_.GlobalTheory.T
