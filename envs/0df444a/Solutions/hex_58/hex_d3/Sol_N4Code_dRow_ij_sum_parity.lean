-- Prove2me | solution 1 for N4Code.dRow_ij_sum_parity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:23:21.399822+00:00
-- url     : https://prove2.me/submissions/fb9a4195-e86a-48b3-a670-09f2676ab001

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_24.hex_6c.Thm_N4Code_dRow23_sum_decomp_general

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (i j : Fin 4) (y : Word n) :
    Even (dRow C i y + dRow C j y) ↔ Even (hammingDist (row C i) (row C j)) := by
  constructor
  · intro heven
    rcases heven with ⟨m, hm⟩
    rcases dRow23_sum_decomp_general C i j y with ⟨K, hK⟩
    have hle : K ≤ m := by
      have hd2 : hammingDist (row C i) (row C j) + 2 * K = 2 * m := by
        rw [← hK, hm]
        omega
      omega
    refine ⟨m - K, ?_⟩
    omega
  · intro heven
    rcases heven with ⟨m, hm⟩
    rcases dRow23_sum_decomp_general C i j y with ⟨K, hK⟩
    refine ⟨m + K, ?_⟩
    rw [hK, hm]
    omega
end N4Code
