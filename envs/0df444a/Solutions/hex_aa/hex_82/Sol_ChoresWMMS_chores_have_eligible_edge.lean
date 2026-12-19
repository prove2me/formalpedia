-- Prove2me | solution 1 for ChoresWMMS.chores_have_eligible_edge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:04:44.822657+00:00
-- url     : https://prove2.me/submissions/c9dbd087-c143-40bf-94ac-e050e3b306c7

import Mathlib

open Finset

theorem solution {N M : Type} [Fintype N] [Nonempty N] [Fintype M] [DecidableEq N]
    (w : N → ℝ) (hw : ∀ i, 0 < w i) (c : N → M → ℝ) (hc : ∀ i h, 0 ≤ c i h)
    (B : N → M → N) (hB : ∀ i j, ∑ h ∈ univ.filter (fun h => B i h = j), c i h ≤ w j)
    (ρ : ℝ) (hρ : 1 ≤ ρ) :
    ∃ i, (∀ j, w j ≤ w i) ∧ ∀ h, c i h ≤ ρ * w i := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image univ w univ_nonempty
  refine ⟨i, fun j => hi j (mem_univ j), fun h => ?_⟩
  have h1 : c i h ≤ ∑ h' ∈ univ.filter (fun h' => B i h' = B i h), c i h' :=
    Finset.single_le_sum (f := fun h' => c i h') (fun h' _ => hc i h') (by simp)
  have h2 := hB i (B i h)
  have h3 := hi (B i h) (mem_univ _)
  have h4 : w i ≤ ρ * w i := by nlinarith [hw i]
  linarith
