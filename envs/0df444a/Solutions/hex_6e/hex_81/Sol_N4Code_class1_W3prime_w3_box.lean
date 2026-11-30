-- Prove2me | solution 1 for N4Code.class1_W3prime_w3_box
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:01:48.713135+00:00
-- url     : https://prove2.me/submissions/39051b48-ad25-482e-9318-8f08a49e5feb

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (w3 : ℕ)
    (hle : count C 3 ≤ count C 6) (hw3le : w3 ≤ count C 3) :
    count C 3 ≤ 2 * w3 + count C 6 ∧ 2 * w3 ≤ count C 3 + count C 6 := by
  constructor <;> omega
end N4Code
