-- Prove2me | solution 1 for BesselTuranWronskianV3.positive_tent_chebyshev_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:16:36.56629+00:00
-- url     : https://prove2.me/submissions/31678dac-6dce-4659-b0fa-c00e8a6f795d

import Definitions.hex_35.hex_64.Def_BesselTuranWronskianV3_8YDVC2
import Theorems.hex_1a.hex_31.Thm_BesselTuranWronskianV3_tent_discrete_second_diff

open BesselTuranWronskianV3

theorem solution (m n : Nat) (hm : 1 ≤ m) (hmn : m < n) :
    let k0 := if (n - m) % 2 == 1 then 1 else 2
    let count := (n + m - k0) / 2
    (∀ j, j < count -> 0 < tentCoeff m n (k0 + 2 * j)) ∧
    (∀ s : Nat -> Int, s 0 = 0 ->
      sumStep2 k0 count (fun k => tentCoeff m n k * diff2 s k) =
        ((n : Int) + (m : Int)) * s (n - m) - ((n : Int) - (m : Int)) * s (n + m)) ∧
    (6 * sumStep2 k0 count (fun k => tentCoeff m n k * (k : Int)) =
      (m : Int) * (n : Int) * ((n : Int) * (n : Int) - (m : Int) * (m : Int))) := by
  by_cases hodd : (n - m) % 2 = 1
  · simp only [hodd, beq_self_eq_true, ite_true]
    exact tent_discrete_second_diff m n 1 hm hmn (Or.inl ⟨hodd, rfl⟩)
  · have heven : (n - m) % 2 = 0 := by omega
    simp only [heven]
    have h01 : ((0 == 1) = true) = False := by decide
    simp only [h01, ite_false]
    exact tent_discrete_second_diff m n 2 hm hmn (Or.inr ⟨heven, rfl⟩)
