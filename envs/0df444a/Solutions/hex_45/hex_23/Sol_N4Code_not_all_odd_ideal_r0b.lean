-- Prove2me | solution 1 for N4Code.not_all_odd_ideal_r0b
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:46:14.454146+00:00
-- url     : https://prove2.me/submissions/0b52ea0a-12e7-4640-9dad-aa02cc0a6757

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {k : ℕ} (_hk : 2 ≤ k) :
    ¬ (Odd (k + 1) ∧ Odd k ∧ Odd (k - 1)) := by
  rintro ⟨h1, h2, h3⟩
  rcases h1 with ⟨a, ha⟩
  rcases h2 with ⟨b, hb⟩
  omega
end N4Code
