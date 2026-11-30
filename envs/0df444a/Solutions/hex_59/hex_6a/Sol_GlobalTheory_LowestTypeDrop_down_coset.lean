-- Prove2me | solution 1 for GlobalTheory.LowestTypeDrop.down_coset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:54:56.327039+00:00
-- url     : https://prove2.me/submissions/2641f7b7-c68b-4a5f-b55b-6488e99b4f46

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_ef.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestTypeNotJointShapeSmallerPairs
import Theorems.hex_0a.hex_ba.Thm_GlobalTheory_LowestTypeDrop_up_coset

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
theorem _root_.solution (t : ℕ) (e : ℚ) (hk : ∃ k : ℤ, e = ((t : ℚ) + 1) / 2 + k)
    (h : e ≤ -(((t : ℚ) + 1) / 2)) : ∃ k : ℕ, e = -(((t : ℚ) + 1) / 2) - k := by
  obtain ⟨k, hk⟩ := hk
  obtain ⟨j, hj⟩ := up_coset (((t : ℚ) + 1) / 2) (-e) ⟨-k - t - 1, by rw [hk]; push_cast; ring⟩
    (by linarith)
  exact ⟨j, by linarith⟩
end GlobalTheory.LowestTypeDrop
