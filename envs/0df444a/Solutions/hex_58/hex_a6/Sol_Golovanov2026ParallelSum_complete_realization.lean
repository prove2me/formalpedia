-- Prove2me | solution 1 for Golovanov2026ParallelSum.complete_realization
-- status  : ACCEPTED   (prove)
-- author  : @solvestairs
-- created : 2026-12-13T10:25:28.225554+00:00
-- url     : https://prove2.me/submissions/95546d60-cc29-4b08-8fa3-d6f9037e97fe

import Theorems.hex_30.hex_d9.Thm_Golovanov2026ParallelSum_kernel_dimension_split
import Theorems.hex_9e.hex_13.Thm_Golovanov2026ParallelSum_rank_kernel_image

/-!
# Parallel sums of nilpotents over an infinite field

Golovanov, arXiv:2611.33877v2, Theorem 3.1.
Apply Lemma 2.1 to a realizing pair. Conversely choose the positive
kernel split (1, nullity T − 1) in the prescribed-dimensions theorem.
-/

open Matrix Golovanov2026ParallelSum

theorem solution {F : Type*} [Field F] [Infinite F] (m : ℕ) (hm : 2 ≤ m)
    (T : Matrix (Fin m) (Fin m) F) : IsNilpotentResidue T ↔ T.rank ≤ m - 2 := by
  constructor
  · rintro ⟨N, C, hn, hc, hS, rfl⟩
    exact (rank_kernel_image N C hS).2.2.2.2 hn hc
  · intro h
    obtain ⟨N, C, hn, hc, hS, he, _, _⟩ :=
      kernel_dimension_split m hm T 1 (m - T.rank - 1) le_rfl (by omega) (by omega)
    exact ⟨N, C, hn, hc, hS, he⟩
