-- Prove2me | solution 1 for DiffusionBanner.composite_score_closed_form
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:30:07.869061+00:00
-- url     : https://prove2.me/submissions/75c45293-a880-4ba6-ba4d-135c1cf912e9

import Definitions.hex_0d.hex_a5.Def_DiffusionBanner_CompositeScore
open Finset DiffusionBanner

theorem solution {E : Type*} [AddCommGroup E] [Module ℝ E]
    (n : ℕ) (hn : 1 ≤ n) (w : ℕ → ℝ) (S : ℕ → E) :
    compositeScore n w S =
      (∏ i ∈ Icc 1 (n - 1), w i) • S 1 +
        ∑ i ∈ Icc 2 n, ((∏ j ∈ Icc 1 (n - i), w j) * (1 - w (n - i + 1))) • S i := by
  let P := fun k => ∏ j ∈ Icc 1 k, w j
  let term := fun i => (P (n-i) * (1-w (n-i+1))) • S i
  have aux (k : ℕ) (hk : k+1 ≤ n) :
      P (n-(k+1)) • compositeScoreAux n w S (k+1) =
        P (n-1) • S 1 + ∑ i ∈ Icc 2 (k+1), term i := by
    induction k with
    | zero => simp [compositeScoreAux]
    | succ k ih =>
      have shift : n-(k+1) = n-(k+2)+1 := by omega
      have step : P (n-(k+1)) = P (n-(k+2)) * w (n-(k+2)+1) := by
        rw [shift]; exact prod_Icc_succ_top (by omega) w
      have prev := ih (by omega)
      rw [step] at prev
      simp only [compositeScoreAux, smul_add, smul_smul]
      rw [show n+1-(k+2) = n-(k+2)+1 by omega, prev, sum_Icc_succ_top (show 2 ≤ (k+1)+1 by omega) term]
      dsimp only [term]
      abel
  obtain ⟨k,hk⟩ : ∃ k, n=k+1 := ⟨n-1, by omega⟩
  have last := aux k (by omega)
  rw [← hk] at last
  simpa [P, term, compositeScore] using last
