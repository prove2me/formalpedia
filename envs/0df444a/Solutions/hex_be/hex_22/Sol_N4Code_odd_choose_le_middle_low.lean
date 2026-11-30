-- Prove2me | solution 1 for N4Code.odd_choose_le_middle_low
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:04:15.467507+00:00
-- url     : https://prove2.me/submissions/2b0ace94-e12e-4cd7-8a6e-3e2bfdbb3a37

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {c5 r : ℕ} (hodd : Odd c5) :
    Nat.choose c5 r ≤ Nat.choose c5 ((c5 - 1) / 2) := by
  have hle := Nat.choose_le_middle r c5
  rcases hodd with ⟨k, hk⟩
  have hk' : c5 = 2 * k + 1 := by omega
  have hdiv : c5 / 2 = (c5 - 1) / 2 := by rw [hk']; omega
  simpa [hdiv] using hle
end N4Code
