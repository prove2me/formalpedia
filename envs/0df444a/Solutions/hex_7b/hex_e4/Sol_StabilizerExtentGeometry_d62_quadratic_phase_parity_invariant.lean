-- Prove2me | solution 1 for StabilizerExtentGeometry.d62_quadratic_phase_parity_invariant
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:06:13.217313+00:00
-- url     : https://prove2.me/submissions/e19c8e17-97bc-4ae0-843c-c6631382ed86

import Definitions.hex_12.hex_45.Def_StabilizerExtentGeometry_83JB5A
import Theorems.hex_45.hex_33.Thm_StabilizerExtentGeometry_false_bxor
import Theorems.hex_09.hex_4b.Thm_StabilizerExtentGeometry_foldl_xor_split

open StabilizerExtentGeometry

theorem solution (s : Fin 6 → Bool) (Q : Fin 6 → Fin 6 → Bool) :
    sixteenFoldParity s Q = false := by
  unfold sixteenFoldParity allOnesEval edgeEval
  have hsplit := foldl_xor_split (fun p : Fin 6 × Fin 6 => xor (s p.1) (s p.2))
    (fun p : Fin 6 × Fin 6 => Q p.1 p.2) all15Pairs false false
  simp only [false_bxor] at hsplit
  rw [hsplit]
  let linEdges := all15Pairs.foldl (fun acc p => xor acc (xor (s p.1) (s p.2))) false
  let quadSum := all15Pairs.foldl (fun acc p => xor acc (Q p.1 p.2)) false
  let linAll := xor (s 0) (xor (s 1) (xor (s 2) (xor (s 3) (xor (s 4) (s 5)))))
  have hlin : linEdges = linAll := by
    change all15Pairs.foldl (fun acc p => xor acc (xor (s p.1) (s p.2))) false =
      xor (s 0) (xor (s 1) (xor (s 2) (xor (s 3) (xor (s 4) (s 5)))))
    unfold all15Pairs
    simp only [List.foldl]
    cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;> rfl
  change xor (xor linEdges quadSum) (xor linAll quadSum) = false
  rw [hlin]
  cases linAll <;> cases quadSum <;> rfl
