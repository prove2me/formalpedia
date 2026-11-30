-- Prove2me | solution 1 for GlobalTheory.T.valuation_frobenius_sum_sub_le_natCast_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:31:39.913393+00:00
-- url     : https://prove2.me/submissions/c6ce707b-27c2-46e2-b3b3-73289bfd5ab4

import Mathlib
import Definitions.hex_1d.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationFrobeniusSumSubLeNatCastPrime
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_f1.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationFrobeniusSumSubLeNatCastPrimeStatement
import Theorems.hex_ca.hex_9d.Thm_P2M_GlobalTheory_AlmostEt_frob_sum_sub_le__429e01e5c037


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
open scoped NNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (L : Type) [Field L] (v : Valuation L ℝ≥0) (p : ℕ), p.Prime → ∀ (ι : Type) (s : Finset ι) (x : ι → L), (∀ i ∈ s, v (x i) ≤ 1) → v ((∑ i ∈ s, x i) ^ p - ∑ i ∈ s, x i ^ p) ≤ v (p : L) := by
  first | exact @GlobalTheory.AlmostEt.frob_sum_sub_le' | exact GlobalTheory.AlmostEt.frob_sum_sub_le' | (intros; apply GlobalTheory.AlmostEt.frob_sum_sub_le' <;> assumption)
end _root_.GlobalTheory.T
