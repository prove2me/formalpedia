-- Prove2me | solution 1 for AutobidInapprox.msafe_null_item
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:26:06.953374+00:00
-- url     : https://prove2.me/submissions/6a4974a6-01a6-4cc8-93b8-1a06749ebab7

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Definitions.hex_c3.hex_f0.Def_AutobidInapprox_UpdateRules

noncomputable section
open Classical ENNReal
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (j : S)
    (hM : 1 ≤ I.M) (hj : ∀ i, I.val i j = 0) (i i' : N) (hii' : i' ≠ i) (μ c : ℝ) :
    (∀ mi, ¬ I.PacingDominated i mi) ∧ I.msafe μ i = 0 ∧
      ∀ ψ : ℝ≥0∞ → ℝ, ¬ IsSafeUpdate I.M (I.msafe μ i) c ψ := by
  have hnd : ∀ mi, ¬ I.PacingDominated i mi := by
    rintro mi ⟨m', -, hm'M, h⟩
    have := h (fun _ => 1) (fun _ _ => ⟨le_rfl, hM⟩) j (fun k _ => by rw [hj k, hj i]; simp)
      i' hii'
    rw [hj i', hj i] at this
    simp at this
  have hms : I.msafe μ i = 0 := by
    unfold Instance.msafe
    have : {mi | 1 ≤ mi ∧ I.PacingDominated i mi} = ∅ := by
      ext mi; simp [hnd mi]
    rw [this, Real.sSup_empty, mul_zero]
  refine ⟨hnd, hms, fun ψ hψ => ?_⟩
  rw [hms] at hψ
  obtain ⟨-, hrange, hlow, -⟩ := hψ
  have h1 := (hrange 0).1
  rw [hlow 0 (by simp)] at h1
  linarith
