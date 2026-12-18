-- Prove2me | solution 1 for RandRegSparse.theorem_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:46:45.567372+00:00
-- url     : https://prove2.me/submissions/fbc3841e-81dd-4546-a21c-e79d66e6da64

import Theorems.hex_ae.hex_65.Thm_RandRegSparse_theorem_4_3_a
import Theorems.hex_2a.hex_b3.Thm_RandRegSparse_theorem_4_3_b

open RandRegSparse

theorem solution (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ d : ℕ,
      (Real.log (1 / ε) + c * ε * Real.log (1 / ε) ^ 2) / Real.log (1 / (1 - p)) ≤ (d : ℝ) →
      ∀ θ : ℝ, 0 < θ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even (n * d) →
        1 - θ ≤ AFIsingKS.cmProb (fun M : AFIsingKS.Matching n d =>
          SparseMatchingDesign.matchingLoss p ⊤ (AFIsingKS.toGraph M) ≤ ε * n)) ∧
    (∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ d : ℕ,
      (1 + δ) * Real.log n / Real.log (1 / (1 - p)) ≤ (d : ℝ) → Even (n * d) →
        AFIsingKS.cmE (K := ℝ) (fun M : AFIsingKS.Matching n d =>
            SparseMatchingDesign.matchingLoss p ⊤ (AFIsingKS.toGraph M)) ≤
          C * (n : ℝ) ^ (-δ / 8) ∧
        1 - C * (n : ℝ) ^ (-δ / 16) ≤ AFIsingKS.cmProb (fun M : AFIsingKS.Matching n d =>
          SparseMatchingDesign.matchingLoss p ⊤ (AFIsingKS.toGraph M) ≤ (n : ℝ) ^ (-δ / 16))) :=
  ⟨theorem_4_3_a p hp0 hp1, theorem_4_3_b p hp0 hp1⟩
