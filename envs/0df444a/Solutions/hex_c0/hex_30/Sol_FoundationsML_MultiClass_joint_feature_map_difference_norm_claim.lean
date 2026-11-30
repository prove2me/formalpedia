-- Prove2me | solution 1 for FoundationsML.MultiClass.joint_feature_map_difference_norm_claim
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:08:16.477215+00:00
-- url     : https://prove2.me/submissions/af56a568-6b69-400e-87dc-3adc87dd0aaf

import Mathlib

open Finset

theorem solution : ¬ (∀ (D K : ℕ) {Y : Type} [Fintype Y] [Nonempty Y] (φ : Fin D → ℝ)
    (Λ : Y → Fin K → ℝ) (y y' : Y),
    ∑ p : Fin D × Fin K, (φ p.1 * Λ y p.2 - φ p.1 * Λ y' p.2) ^ 2 ≤
      2 * (∑ d, φ d ^ 2) * univ.sup' univ_nonempty (fun z => ∑ k, Λ z k ^ 2)) := by
  intro h
  have h1 := h 1 1 (Y := Bool) (fun _ => 1) (fun b _ => if b then 1 else -1) true false
  have hs : (univ.sup' univ_nonempty fun z : Bool => ∑ k : Fin 1, (if z then (1 : ℝ) else -1) ^ 2) = 1 := by
    refine le_antisymm (sup'_le _ _ fun z _ => ?_) ?_
    · cases z <;> simp
    · have := le_sup' (fun z : Bool => ∑ k : Fin 1, (if z then (1 : ℝ) else -1) ^ 2) (mem_univ true)
      simp at this; simp [this]
  rw [hs] at h1
  norm_num at h1
