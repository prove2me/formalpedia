-- Prove2me | solution 2 for ParityEntropyCodeV3.cert_hamming743_code_parameters
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:42:52.289454+00:00
-- url     : https://prove2.me/submissions/8b0a8f23-834d-418b-a981-719d2b8fcaea

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3

theorem solution :
    ((List.range 128).filter isHamming743).length = 16 ∧
    (((List.range 128).filter (fun x => isHamming743 x && x != 0)).all
      (fun x => 3 ≤ popcount 7 x)) = true ∧
    (hamming743Duals.all (fun c => popcount 7 c == 4)) = true ∧
    (hamming743Duals.all (fun c =>
      ((List.range 128).filter isHamming743).all (fun x => (popcount 7 (x &&& c)) % 2 == 0))) = true ∧
    (7 * (2 - 1) = 7 ∧ 2 * (2 - 1) + 1 * 8 = 10) := by
  decide
