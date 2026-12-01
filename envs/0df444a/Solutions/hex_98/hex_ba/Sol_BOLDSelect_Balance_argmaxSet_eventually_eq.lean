-- Prove2me | solution 1 for BOLDSelect.Balance.argmaxSet_eventually_eq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T23:16:23.745076+00:00
-- url     : https://prove2.me/submissions/eec89e6d-7a3f-4b5b-b87c-890ffaa56821

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
open BOLDSelect.Balance

private theorem argmaxSet_eq_of_forall' {M : ℕ} (θ : Fin M → ℝ) (A : Finset (Fin M)) (m : ℝ)
    (hA : A.Nonempty) (hin : ∀ x ∈ A, θ x = m) (hout : ∀ x ∉ A, θ x < m) :
    argmaxSet θ = A := by
  obtain ⟨a0, ha0⟩ := hA
  ext y
  simp only [argmaxSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    by_contra hy
    have := h a0
    rw [hin a0 ha0] at this
    linarith [hout y hy]
  · intro hy z
    rw [hin y hy]
    by_cases hz : z ∈ A
    · rw [hin z hz]
    · exact (hout z hz).le

theorem solution {M : ℕ} (θ : ℕ → Fin M → ℝ) (ℓ : Fin M → ℝ)
    (hθ : ∀ x, Tendsto (fun n => θ n x) atTop (𝓝 (ℓ x))) (A : Finset (Fin M)) (m : ℝ)
    (hA : A.Nonempty) (hin : ∀ x ∈ A, ∀ᶠ n in atTop, θ n x = m) (hout : ∀ x ∉ A, ℓ x < m) :
    ∀ᶠ n in atTop, argmaxSet (θ n) = A := by
  have h1 : ∀ᶠ n in atTop, ∀ x, (x ∈ A → θ n x = m) ∧ (x ∉ A → θ n x < m) := by
    rw [eventually_all]
    intro x
    by_cases hx : x ∈ A
    · filter_upwards [hin x hx] with n hn using ⟨fun _ => hn, fun h => absurd hx h⟩
    · filter_upwards [(hθ x).eventually (gt_mem_nhds (hout x hx))] with n hn
        using ⟨fun h => absurd h hx, fun _ => hn⟩
  filter_upwards [h1] with n hn
  exact argmaxSet_eq_of_forall' (θ n) A m hA (fun x hx => (hn x).1 hx) (fun x hx => (hn x).2 hx)

