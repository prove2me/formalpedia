-- Prove2me | solution 2 for N4Code.r2_base_counts
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:45:05.40166+00:00
-- url     : https://prove2.me/submissions/24e1bc61-e7f2-4419-ba5d-73abb5d02fea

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
theorem _root_.solution {A B C k : ℕ} (hk : 1 ≤ k) (hord : C ≤ B ∧ B ≤ A)
    (hsum : A + B + C = k + k + (k - 1)) (hsp : A - C ≤ 1) :
    A = k ∧ B = k ∧ C = k - 1 := by
  have hABC : (A = C ∧ B = C) ∨ (A = C + 1 ∧ B = C) ∨ (A = C + 1 ∧ B = C + 1) := by
    have hA : A = C ∨ A = C + 1 := by omega
    rcases hA with hA0 | hA1
    · left
      constructor <;> omega
    · have hB : B = C ∨ B = C + 1 := by omega
      rcases hB with hB0 | hB1
      · exact Or.inr (Or.inl ⟨hA1, hB0⟩)
      · exact Or.inr (Or.inr ⟨hA1, hB1⟩)
  rcases hABC with hC | hC | hC
  · exfalso
    have : C + C + C = k + k + (k - 1) := by omega
    omega
  · exfalso
    have : C + C + C + 1 = k + k + (k - 1) := by omega
    omega
  · rcases hC with ⟨hA, hB⟩
    have hC' : C = k - 1 := by
      have : C + C + C + 2 = k + k + (k - 1) := by omega
      omega
    constructor
    · omega
    · constructor
      · omega
      · exact hC'
end N4Code
