-- Prove2me | solution 1 for N4Code.sum_ite_eq_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:01:59.099076+00:00
-- url     : https://prove2.me/submissions/967f8553-7c97-4048-96ef-5a50ae1fc380

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {d B X : ℕ} (hd : 1 ≤ d) :
    (∑ i ∈ Finset.Icc 0 (d - 1), if X = i then B else 0) = if X < d then B else 0 := by
  by_cases hX : X < d
  · rw [if_pos hX]
    have hmem : X ∈ Finset.Icc 0 (d - 1) := by
      simp [Finset.mem_Icc]
      omega
    calc
      (∑ i ∈ Finset.Icc 0 (d - 1), if X = i then B else 0) = if X = X then B else 0 :=
        Finset.sum_eq_single X (by intro i hi hne; rw [if_neg (by intro h; exact hne h.symm)])
          (by intro hne; exact False.elim (hne hmem))
      _ = B := by simp
  · rw [if_neg hX]
    apply Finset.sum_eq_zero
    intro i hi
    have hi' : i < d := by
      have hle : i ≤ d - 1 := (Finset.mem_Icc.mp hi).2
      omega
    have hne : X ≠ i := by
      intro heq
      have : X < d := by simpa [heq] using hi'
      exact hX this
    rw [if_neg hne]
end N4Code
