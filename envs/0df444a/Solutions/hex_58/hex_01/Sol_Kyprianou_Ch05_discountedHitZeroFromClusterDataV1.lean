-- Prove2me | solution 1 for Kyprianou.Ch05.discountedHitZeroFromClusterDataV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T23:25:23.370345+00:00
-- url     : https://prove2.me/submissions/1c5b270b-70f1-461b-8b7e-d8a91d0811cf

import Mathlib
import Theorems.hex_b2.hex_b3.Thm_Kyprianou_Ch05_discountedHitClusterLocalGapV1
import Theorems.hex_9c.hex_21.Thm_Kyprianou_Ch05_discountedGridLocalGapContradictionV1
open MeasureTheory Filter Set Function Topology
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Combine the proved local gap and grid contradiction at half the positive return payoff to force the return payoff to vanish. -/
theorem solution
    (h : ℝ → ℝ) (hb : ∀ x, h x ∈ Icc (0 : ℝ) 1)
    (hmul : ∀ x y, h x * h y ≤ h (x + y))
    (hdecay : ∀ a r : ℝ, 0 < a → r ≠ 0 →
      ∃ k : ℕ, 0 < k ∧ h ((k : ℝ) * r) < a)
    (hcover : ∀ a : ℝ, 0 < a →
      ∃ C : Set ℝ, IsClosed C ∧ volume C = 0 ∧
        ∀ x, a ≤ h x → |x| ∈ C)
    (hnear : ∀ a ε : ℝ, 0 < a → a < h 0 → 0 < ε →
      ∃ r : ℝ, r ≠ 0 ∧ |r| < ε ∧ a ≤ h r)
    (hcluster : 0 < h 0 → ∀ (y : ℕ → ℝ) (c : ℝ),
      (∀ n, y n ≠ 0) → Tendsto y atTop (nhds 0) →
      Tendsto (h ∘ y) atTop (nhds c) → c = 0 ∨ c = h 0 ∨ c = 1) :
    h 0 = 0 := by
  by_contra hn
  have hp : 0 < h 0 := lt_of_le_of_ne (hb 0).1 (Ne.symm hn)
  let a := h 0 / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have ha0 : a < h 0 := by dsimp [a]; linarith
  have ha1 : a < 1 := by dsimp [a]; linarith [(hb 0).2]
  obtain ⟨δ, hδ, hgap⟩ := Kyprianou.Ch05.discountedHitClusterLocalGapV1
    h a ha ha0 ha1 (hcluster hp)
  obtain ⟨C, hc, hz, hC⟩ := hcover a ha
  exact Kyprianou.Ch05.discountedGridLocalGapContradictionV1 h a δ ha hδ
    C hc hz hC hmul (fun r hr => hdecay a r ha hr) hgap
    (fun ε hε => hnear a ε ha ha0 hε)

