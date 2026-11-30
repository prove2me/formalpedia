-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5F.completed_partial_map_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:51:50.12718+00:00
-- url     : https://prove2.me/submissions/131663fb-cf1e-4616-bf62-5ac26a8268f6

import Definitions.hex_c8.hex_d8.Def_V7_Proofs_Stage5AboveTwoLowerS5F_ObjectiveData
import Definitions.hex_3b.hex_b3.Def_V7_Proofs_Stage5AboveTwoLowerS5F_CompletedTrace
import Theorems.hex_fd.hex_e9.Thm_V7_Stage5AboveTwoLowerS5F_unitCompletionData_assumptions
import Theorems.hex_35.hex_e0.Thm_V7_aboveLowerExactPairCompletion


set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5F
open Stage5AboveTwoLower
open Stage5AboveTwoLowerS5A2Envelope
namespace V7.Stage5AboveTwoLowerS5F
theorem _root_.solution {p : ℝ} {d T : ℕ}
    (algorithm : DeterministicExactPairAlgorithm d)
    (hp : 2 < p) (hd : 2 ≤ d) (hT : 1 ≤ T) (hTd : T ≤ d)
    {t : ℕ} (ht : t ≤ T) :
    (List.range t).map (fun s =>
      (unitCompletionData p d T algorithm hT hTd).completedOracle.observe
        ((unitCompletionData p d T algorithm hT hTd).queries s)) =
    (List.range t).map (fun s =>
      ((unitCompletionData p d T algorithm hT hTd).partialOracle s).observe
        ((unitCompletionData p d T algorithm hT hTd).queries s)) := by
  let data := unitCompletionData p d T algorithm hT hTd
  have hassum := unitCompletionData_assumptions algorithm hp hd hT hTd
  have hexact := V7.aboveLowerExactPairCompletion p hp d T data hassum
  apply List.map_congr_left
  intro s hs
  apply hexact s
  exact lt_of_lt_of_le (List.mem_range.mp hs) ht
end V7.Stage5AboveTwoLowerS5F
