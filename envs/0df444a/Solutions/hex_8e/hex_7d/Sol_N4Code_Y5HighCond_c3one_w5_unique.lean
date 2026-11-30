-- Prove2me | solution 1 for N4Code.Y5HighCond_c3one_w5_unique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:04:36.014831+00:00
-- url     : https://prove2.me/submissions/51534582-ef28-4412-b2b0-988929175c80

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) {w1 w5 w5' w6 : ℕ}
    (h1 : Y5HighCondC3one C w1 w5 w6) (h2 : Y5HighCondC3one C w1 w5' w6) :
    w5 = w5' := by
  rcases h1 with ⟨heq1, _, hw5le⟩
  rcases h2 with ⟨heq2, _, hw5le'⟩
  have hw5le1 : w5 ≤ count C 5 := by omega
  have hw5le2 : w5' ≤ count C 5 := by omega
  omega
end N4Code
