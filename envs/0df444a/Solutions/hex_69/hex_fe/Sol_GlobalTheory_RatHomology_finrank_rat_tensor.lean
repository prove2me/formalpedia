-- Prove2me | solution 1 for GlobalTheory.RatHomology.finrank_rat_tensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:18:11.301353+00:00
-- url     : https://prove2.me/submissions/7d0e29ad-20e8-4810-b1c1-7f66f0c592ef

import Mathlib
import Definitions.hex_68.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyHomologyEquiv
import Definitions.hex_16.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankRatHomology

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits TensorProduct
open GlobalTheory GlobalTheory.RatHomology
namespace GlobalTheory.RatHomology
theorem _root_.solution (M : Type) [AddCommGroup M] [Module ℤ M] :
    Module.finrank ℚ (ℚ ⊗[ℤ] M) = Module.finrank ℤ M := by
  rw [← IsLocalizedModule.finrank_eq (nonZeroDivisors ℤ) (TensorProduct.mk ℤ ℚ M 1) le_rfl,
    ← IsFractionRing.finrank_right_eq ℤ ℚ]
end GlobalTheory.RatHomology
