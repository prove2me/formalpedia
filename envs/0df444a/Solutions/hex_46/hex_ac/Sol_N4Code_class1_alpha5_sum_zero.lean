-- Prove2me | solution 1 for N4Code.class1_alpha5_sum_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T06:12:54.908606+00:00
-- url     : https://prove2.me/submissions/67bd0f7f-f2dd-487d-84cf-ce8739b179f7

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_32.hex_43.Thm_N4Code_alpha5_cumulative_eq_threshold
import Theorems.hex_da.hex_46.Thm_N4Code_alpha5_threshold_eq_W5Sum

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (d : ℕ) (hd : 1 ≤ d)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (h1 : count C 1 = 1) (hcol : C t = col1)
    (hpar35 : Even (count C 5) ↔ Even (count C 6))
    (hpar36 : Even (count C 3) ↔ Even (count C 6))
    (_hpar53 : Even (count C 5) ↔ Even (count C 3))
    (h35 : count C 3 ≤ count C 5) (_h36 : count C 3 ≤ count C 6)
    (htotal : totalCounts C {1, 3, 5, 6} = n) (h0 : count C 3 = 0) :
    (∑ i ∈ Finset.Icc 0 (d - 1), alpha5 C t i) = 0 := by
  have hW5 : W5Sum C d = 0 := by
    unfold W5Sum
    apply Finset.sum_eq_zero
    intro w3 hw3
    have hw3 : w3 = 0 := by
      have hw3le : w3 ≤ count C 3 := (Finset.mem_Icc.mp hw3).2
      omega
    apply Finset.sum_eq_zero
    intro w6 hw6
    by_cases hW : W5mem C d w3 w6
    · exfalso
      rcases hW with ⟨hsum, hdiff, _, _, _⟩
      rw [hw3] at hsum hdiff
      omega
    · rw [if_neg hW]
  rw [alpha5_cumulative_eq_threshold C t d hd htypes h1 hcol]
  rw [alpha5_threshold_eq_W5Sum C d hd hpar35 hpar36 htotal h1 h35]
  exact hW5
end N4Code
