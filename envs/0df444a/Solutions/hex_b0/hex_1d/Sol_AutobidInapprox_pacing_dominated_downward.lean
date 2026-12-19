-- Prove2me | solution 1 for AutobidInapprox.pacing_dominated_downward
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:21:17.198687+00:00
-- url     : https://prove2.me/submissions/9f2864d1-4872-4a96-9137-2fb57c236b75

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (hM : 1 ≤ I.M) (i : N) (mi mi' : ℝ) (hle : mi' ≤ mi) (h : I.PacingDominated i mi) :
    I.PacingDominated i mi' ∧
      ∀ μ : ℝ, μ ≤ 1 → 1 ≤ mi → (1 - μ) * mi ≤ I.msafe μ i := by
  obtain ⟨m', hlt, hM', hdom⟩ := h
  refine ⟨⟨m', lt_of_le_of_lt hle hlt, hM', hdom⟩, fun μ hμ h1 => ?_⟩
  have hbdd : BddAbove {x : ℝ | 1 ≤ x ∧ I.PacingDominated i x} :=
    ⟨I.M, fun y hy => by obtain ⟨m'', h1, h2, _⟩ := hy.2; linarith⟩
  have hmem : mi ∈ {x : ℝ | 1 ≤ x ∧ I.PacingDominated i x} := ⟨h1, m', hlt, hM', hdom⟩
  show (1 - μ) * mi ≤ (1 - μ) * sSup {x : ℝ | 1 ≤ x ∧ I.PacingDominated i x}
  exact mul_le_mul_of_nonneg_left (le_csSup hbdd hmem) (by linarith)
