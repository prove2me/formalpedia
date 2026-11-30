-- Prove2me | solution 1 for V7.Stage7StrictRandomizedExpected.hittingTime_gt_of_no_success_before
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:04:52.31724+00:00
-- url     : https://prove2.me/submissions/8f90e7b9-80f5-40ca-bb69-ed550930659a

import Definitions.hex_e3.hex_ce.Def_V7_Proofs_Stage7StrictRandomizedExpected_Randomized
import Definitions.hex_c1.hex_f5.Def_V7_Proofs_Stage7StrictRandomizedExpected_Expected

set_option autoImplicit true
open MeasureTheory
open V7 V7.Stage7StrictRandomizedExpected
open Stage6StrictDeterministic
attribute [local instance] Classical.propDecidable
namespace V7.Stage7StrictRandomizedExpected
theorem _root_.solution
    (method : StrictLocalMethod) (oracle : PairOracle 1)
    (traces : ℕ → StrictTranscript) (N : ℕ)
    (hfail : ∀ m ≤ N, ¬ StrictSuccessThrough method oracle (traces m) m) :
    (N : ENNReal) < strictHittingTime method oracle traces := by
  unfold strictHittingTime
  rw [lt_sInf_iff]
  refine ⟨((N + 1 : ℕ) : ENNReal), ?_, ?_⟩
  · exact_mod_cast Nat.lt_succ_self N
  intro t ht
  rcases ht with ⟨m, rfl, hsuccess⟩
  have hNm : N < m := by
    by_contra hnot
    exact hfail m (Nat.le_of_not_gt hnot) hsuccess
  have hsucc : N + 1 ≤ m := by omega
  exact_mod_cast hsucc
end V7.Stage7StrictRandomizedExpected
