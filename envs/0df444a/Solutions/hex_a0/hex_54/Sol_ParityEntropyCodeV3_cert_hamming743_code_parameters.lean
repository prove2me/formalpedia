-- Prove2me | solution 1 for ParityEntropyCodeV3.cert_hamming743_code_parameters
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T14:09:26.892955+00:00
-- url     : https://prove2.me/submissions/ec256635-a246-48da-8f04-b7815146064c

import Mathlib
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
  decide +kernel
