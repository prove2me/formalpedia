-- Prove2me | solution 1 for GlobalTheory.T.isAdicComplete_twistedInvariantLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:52:11.210129+00:00
-- url     : https://prove2.me/submissions/e6934c73-d6c6-4be2-995a-a9a62d8efa24

import Mathlib
import Definitions.hex_a8.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAdicCompleteTwistedInvariantLattice
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_a0.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAdicCompleteTwistedInvariantLatticeStatement
import Theorems.hex_5f.hex_56.Thm_P2M_GlobalTheory_BK_BKDat_isAdicComplete_Y__95012f4acacb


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
theorem _root_.solution : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K] [IsUnitBall O K] (l e a : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a] (η H : ℕ) (D : BKDat O K l e a ι η H), IsAdicComplete (Ideal.span {(l : O)}) D.Y' := by
  first | exact @GlobalTheory.BK.BKDat.isAdicComplete_Y' | exact GlobalTheory.BK.BKDat.isAdicComplete_Y' | (intros; apply GlobalTheory.BK.BKDat.isAdicComplete_Y' <;> assumption)
end _root_.GlobalTheory.T
