-- Prove2me | solution 1 for SoftmaxAttnFD.lemma_7_2
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T10:36:39.923942+00:00
-- url     : https://prove2.me/submissions/23817602-5be3-4579-86ee-a403766667a7

import Definitions.hex_0e.hex_91.Def_SoftmaxAttnFD_CanonicalCells

open SoftmaxAttnFD

theorem solution (d : ℕ) (hd : 3 ≤ d) (F : Family d) (y : ℕ → Src d) (S₀ : Finset ℕ) (U : ℕ)
    (hF : IsCappedFamily F S₀ U)
    (hpert : ∀ s ∈ S₀, ∀ u : Fin (d - 1) → ℝ, InBox U u →
      |evalSrc (F.src s) u - evalSrc (y s) u| ≤ 1 / 8)
    (u : Fin (d - 1) → ℝ) (hu : InBox U u) (b L : ℝ) :
    (∀ s ∈ S₀, -L ≤ b + evalSrc (F.src s) u → -L - 1 / 8 ≤ b + evalSrc (y s) u) ∧
    (∀ s ∈ S₀, ¬ -L ≤ b + evalSrc (F.src s) u → b + evalSrc (y s) u < -L + 1 / 8) ∧
    (∀ (S S' : Finset ℕ) (o : ℕ) (vs : Fin d → Fin (d - 1) → ℝ), S'.Nonempty → S' ⊆ S → S ⊆ S₀ →
      F.IsCanonicalCell S' o vs → u ∈ cellSet vs →
      (∀ s ∈ S', ¬ -L ≤ b + evalSrc (F.src s) u) →
      ∀ s ∈ S, -L ≤ b + evalSrc (F.src s) u → s ∈ F.conflictSet S o vs) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s hs h
    have h1 := abs_le.mp (hpert s hs u hu)
    linarith [h1.1, h1.2]
  · intro s hs h
    have h1 := abs_le.mp (hpert s hs u hu)
    have h' := not_le.mp h
    linarith [h1.1, h1.2]
  · intro S S' o vs hne hS'S hSS0 hcell hucell hall s hs hge
    obtain ⟨T, v, hchain, _⟩ := hcell
    have ho := hchain.owner_mem
    have h1 := not_le.mp (hall o ho)
    exact ⟨hs, u, hucell, by linarith⟩
