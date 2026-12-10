-- Prove2me | solution 2 for EuclideanMeanWidthCore.polygon_perimeter_contraction_and_scaling_any_n
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:59:07.97934+00:00
-- url     : https://prove2.me/submissions/0c212056-6a68-4e4b-9f50-bce37743b57d

import Definitions.hex_16.hex_76.Def_EuclideanMeanWidthCore_9VAR7T
import Theorems.hex_86.hex_68.Thm_EuclideanMeanWidthCore_sumInt_le
import Theorems.hex_42.hex_25.Thm_EuclideanMeanWidthCore_sumInt_mul_left

open EuclideanMeanWidthCore

theorem solution (n : Nat) (l l' : Fin n → Int) (c : Int)
    (hcontract : ∀ i, l' i ≤ l i) :
    (sumInt n l' ≤ sumInt n l) ∧
    (sumInt n (fun i => c * l i) = c * sumInt n l) := by
  exact ⟨sumInt_le n l' l hcontract, sumInt_mul_left n c l⟩
