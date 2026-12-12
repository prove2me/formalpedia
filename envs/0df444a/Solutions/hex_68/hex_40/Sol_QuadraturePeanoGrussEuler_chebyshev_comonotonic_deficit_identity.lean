-- Prove2me | solution 1 for QuadraturePeanoGrussEuler.chebyshev_comonotonic_deficit_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:21:17.236022+00:00
-- url     : https://prove2.me/submissions/40b0d168-be59-4fe6-a9f6-9f2d1c1f2ce6

import Definitions.hex_68.hex_b1.Def_QuadraturePeanoGrussEuler_9Z99G8
import Theorems.hex_42.hex_39.Thm_QuadraturePeanoGrussEuler_chebyshev_inner
import Theorems.hex_c3.hex_e1.Thm_QuadraturePeanoGrussEuler_sumPairs_nonneg

open QuadraturePeanoGrussEuler

theorem solution (x y : Nat → Int) :
    ∀ N : Nat,
      (N : Int) * sum1 (fun i => x i * y i) N - sum1 x N * sum1 y N
        = sumPairs (fun i j => (x i - x j) * (y i - y j)) N ∧
      ((∀ i j, 1 ≤ i → i < j → 0 ≤ (x i - x j) * (y i - y j)) →
        sum1 x N * sum1 y N ≤ (N : Int) * sum1 (fun i => x i * y i) N) := by
  intro N
  have hid : (N : Int) * sum1 (fun i => x i * y i) N - sum1 x N * sum1 y N
      = sumPairs (fun i j => (x i - x j) * (y i - y j)) N := by
    induction N with
    | zero => simp [sum1, sumPairs]
    | succ k ih =>
      rw [sum1, sum1, sum1, sumPairs]
      have hcast : (((k + 1 : Nat) : Int)) = (k : Int) + 1 := by omega
      rw [hcast]
      have hinner := chebyshev_inner x y (x (k + 1)) (y (k + 1)) k
      grind
  refine ⟨hid, ?_⟩
  intro hmono
  have hnn : 0 ≤ sumPairs (fun i j => (x i - x j) * (y i - y j)) N :=
    sumPairs_nonneg hmono N
  omega
