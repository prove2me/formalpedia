-- Prove2me | solution 1 for AutobidInapprox.msafe_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:20:22.007754+00:00
-- url     : https://prove2.me/submissions/2e9d3030-1f5a-4d59-a332-6a37b51e6a36

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (hM : 1 ≤ I.M)
    (μ : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (i : N) :
    0 ≤ I.msafe μ i ∧ I.msafe μ i ≤ (1 - μ) * I.M ∧
      ∀ μ' : ℝ, μ ≤ μ' → I.msafe μ' i ≤ I.msafe μ i := by
  set D := {mi : ℝ | 1 ≤ mi ∧ I.PacingDominated i mi}
  have hs0 : 0 ≤ sSup D := Real.sSup_nonneg fun y hy => by linarith [hy.1]
  have hsM : sSup D ≤ I.M := Real.sSup_le (fun y hy => by
    obtain ⟨m', hlt, hle, _⟩ := hy.2
    linarith) (by linarith)
  have hdef : ∀ ν, I.msafe ν i = (1 - ν) * sSup D := fun ν => rfl
  refine ⟨?_, ?_, fun μ' hμ' => ?_⟩
  · rw [hdef]; exact mul_nonneg (by linarith) hs0
  · rw [hdef]; exact mul_le_mul_of_nonneg_left hsM (by linarith)
  · rw [hdef, hdef]; exact mul_le_mul_of_nonneg_right (by linarith) hs0
