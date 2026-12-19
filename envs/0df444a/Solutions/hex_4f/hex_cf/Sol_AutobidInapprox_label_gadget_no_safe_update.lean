-- Prove2me | solution 1 for AutobidInapprox.label_gadget_no_safe_update
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:54:22.348629+00:00
-- url     : https://prove2.me/submissions/b4731166-c9a0-4926-8f9f-294114bf47c7

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_c3.hex_f0.Def_AutobidInapprox_UpdateRules
import Theorems.hex_4b.hex_80.Thm_AutobidInapprox_msafe_zero_of_matching

noncomputable section
open Classical ENNReal
open AutobidInapprox

theorem no_safe_zero (M c : ℝ) (ψ : ℝ≥0∞ → ℝ) : ¬ IsSafeUpdate M 0 c ψ := by
  rintro ⟨-, hrange, hlow, -⟩
  have h1 := (hrange 0).1
  rw [hlow 0 (by simp)] at h1
  linarith

theorem solution :
    (∀ {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (i τ : N) (j : S),
      τ ≠ i → 1 ≤ I.M → 0 ≤ I.val i j → I.M * I.val τ j = I.val i j →
      (∀ k, k ≠ i → k ≠ τ → I.val k j ≤ I.val i j) →
      ∀ (μ c : ℝ) (ψ : ℝ≥0∞ → ℝ), ¬ IsSafeUpdate I.M (I.msafe μ i) c ψ) ∧
    ∀ (L : Type) [Fintype L], 2 ≤ Fintype.card L → ∀ (η M K : ℝ), 0 ≤ η → 1 ≤ M →
      ∀ (σ : L) (μ c : ℝ) (ψ : ℝ≥0∞ → ℝ),
        ¬ IsSafeUpdate M ((labelGadget L η M K).msafe μ σ) c ψ := by
  obtain ⟨hgen, hlab⟩ := msafe_zero_of_matching
  refine ⟨fun I i τ j hτ hM hv hτv hk μ c ψ => ?_, fun L _ hL η M K hη hM σ μ c ψ => ?_⟩
  · rw [(hgen I i τ j hτ hM hv hτv hk).2 μ]; exact no_safe_zero _ c ψ
  · rw [hlab L hL η M K hη hM σ μ]; exact no_safe_zero M c ψ
