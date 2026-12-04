-- Prove2me | solution 1 for PlotkinShmoysTardos.lam_spec
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T17:36:52.242803+00:00
-- url     : https://prove2.me/submissions/b7d1e7a5-7f2b-4fee-8922-8a43e9475fe7

import Mathlib
import Definitions.hex_0b.hex_ed.Def_PlotkinShmoysTardos_relaxedOptimality

open PlotkinShmoysTardos in
theorem solution {m n : ℕ} [NeZero m] (A : Matrix (Fin m) (Fin n) ℝ) (b d : Fin m → ℝ)
    (hd : ∀ i, 0 < d i) (x : Fin n → ℝ) :
    (∀ i, A.mulVec x i ≤ b i + lam A b d x * d i) ∧
      ∀ l : ℝ, (∀ i, A.mulVec x i ≤ b i + l * d i) → lam A b d x ≤ l := by
  constructor
  · intro i
    have h : (A.mulVec x i - b i) / d i ≤ lam A b d x :=
      Finset.le_sup' (fun i => (A.mulVec x i - b i) / d i) (Finset.mem_univ i)
    rw [div_le_iff₀ (hd i)] at h
    linarith
  · intro l hl
    refine Finset.sup'_le _ _ fun i _ => ?_
    rw [div_le_iff₀ (hd i)]
    linarith [hl i]
