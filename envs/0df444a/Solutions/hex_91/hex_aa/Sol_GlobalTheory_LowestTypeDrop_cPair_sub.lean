-- Prove2me | solution 1 for GlobalTheory.LowestTypeDrop.cPair_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T08:39:56.273543+00:00
-- url     : https://prove2.me/submissions/e78ba274-7c2a-4b68-9973-2e00f4035ff6

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_ef.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestTypeNotJointShapeSmallerPairs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
open GlobalTheory GlobalTheory.LowestTypeDrop
namespace GlobalTheory.LowestTypeDrop
theorem _root_.solution (r s i : ℕ) (hr : i ≤ r) (hs : i ≤ s) : cPair (r - i) (s - i) = cPair r s := by
  unfold cPair
  rw [Nat.cast_sub hr, Nat.cast_sub hs]; ring
end GlobalTheory.LowestTypeDrop
