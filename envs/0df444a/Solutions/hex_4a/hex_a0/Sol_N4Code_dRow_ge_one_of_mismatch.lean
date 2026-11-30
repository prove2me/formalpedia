-- Prove2me | solution 1 for N4Code.dRow_ge_one_of_mismatch
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:03:19.080748+00:00
-- url     : https://prove2.me/submissions/e3252f6c-5dd4-4489-bc30-65ec911faa35

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_97.hex_67.Thm_N4Code_dRow_eq_hammingDist


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (j : Fin 4) (t : Fin n) (y : Word n)
    (h : y t ≠ row C j t) : 1 ≤ dRow C j y := by
  rw [dRow_eq_hammingDist]
  unfold hammingDist hammingWeight
  have hsplit := sum_split_at (fun u : Fin n => if bitXor (row C j) y u = true then 1 else 0) t
  rw [hsplit]
  have ht : (if bitXor (row C j) y t = true then 1 else 0) = 1 := by
    have hxor : bitXor (row C j) y t = true := by
      cases hrow : row C j t <;> cases hy : y t <;> simp [bitXor, hrow, hy] at h ⊢
    simp [hxor]
  rw [ht]
  omega
end N4Code
