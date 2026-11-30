-- Prove2me | solution 1 for N4Code.linearWitness_t
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:18:08.943087+00:00
-- url     : https://prove2.me/submissions/62a3f967-17c8-484b-bed6-d7a3cd73397a

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} {a b c : ℕ} (ha : 1 ≤ a) (ha' : a ≤ n3) :
    linearWitness (n3 := n3) (n5 := n5) (n6 := n6) a b c ⟨0, by omega⟩ = true := by
  simp [linearWitness]
  left
  omega
end N4Code
