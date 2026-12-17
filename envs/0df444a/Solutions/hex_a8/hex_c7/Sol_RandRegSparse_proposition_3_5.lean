-- Prove2me | solution 1 for RandRegSparse.proposition_3_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:32:05.138629+00:00
-- url     : https://prove2.me/submissions/009cbba1-e248-425d-b9fa-334d01913e19

import Mathlib
import Definitions.hex_70.hex_0b.Def_RandRegSparse_Flexibility
import Definitions.hex_a7.hex_e4.Def_RandRegSparse_BipartiteConfig
import Theorems.hex_d1.hex_b9.Thm_RandRegSparse_proposition_3_5_ge

open RandRegSparse in
theorem solution (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ δ : ℝ, c₁ * Real.log (Real.log (1 / ε)) / Real.log (1 / ε) ≤ δ →
      ∀ n : ℕ, 1 ≤ n → ∀ V : Finset (Fin n), (V.card : ℝ) = n * p →
      ∀ d : ℕ, (1 + δ) * Real.log (1 / ε) / Real.log (1 / (1 - p)) ≤ (d : ℝ) →
        1 - 3 * n * Real.exp (-(δ * n * ε * Real.log (1 / ε)) / 8) <
          bcmProb (fun σ : BiConfig n d =>
            (1 - ε) * n ≤ fulfilled σ.Adj (bernoulliDemand p V)) := by
  obtain ⟨ε₀, hε₀, c₁, hc₁, h⟩ := proposition_3_5_ge p hp0 hp1
  exact ⟨ε₀, hε₀, c₁, hc₁, fun ε hε hεε δ hδ n hn V hV d hd =>
    h ε hε hεε δ hδ n hn V hV.symm.le d hd⟩
