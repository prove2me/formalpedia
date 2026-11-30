-- Prove2me | solution 1 for GlobalTheory.AlgebraMapNormLeOne.norm_algebraMap_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:23:04.619617+00:00
-- url     : https://prove2.me/submissions/b63aac96-20e5-4727-8050-671294403693

import Mathlib
import Definitions.hex_5c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormAlgebraMapLeOneBis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.AlgebraMapNormLeOne
open Polynomial
namespace GlobalTheory.AlgebraMapNormLeOne
theorem _root_.solution (l : ℕ) [Fact (Nat.Prime l)] (a : ℤ_[l]) :
    ‖algebraMap ℤ_[l] (PadicAlgCl l) a‖ ≤ 1 := by
  calc ‖algebraMap ℤ_[l] (PadicAlgCl l) a‖
      = ‖algebraMap ℚ_[l] (PadicAlgCl l) (algebraMap ℤ_[l] ℚ_[l] a)‖ := by
        rw [← IsScalarTower.algebraMap_apply]
    _ = ‖algebraMap ℤ_[l] ℚ_[l] a‖ := PadicAlgCl.norm_extends l _
    _ ≤ 1 := PadicInt.norm_le_one a
end GlobalTheory.AlgebraMapNormLeOne
