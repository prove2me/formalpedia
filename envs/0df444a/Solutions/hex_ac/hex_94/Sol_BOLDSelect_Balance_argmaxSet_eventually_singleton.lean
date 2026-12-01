-- Prove2me | solution 1 for BOLDSelect.Balance.argmaxSet_eventually_singleton
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T23:17:07.562532+00:00
-- url     : https://prove2.me/submissions/e938db52-1b3a-44f6-b772-f60acab4db28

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
    (hθ : ∀ x, Tendsto (fun n => θ n x) atTop (𝓝 (ℓ x))) (b : Fin M)
    (hb : ∀ y, y ≠ b → ℓ y < ℓ b) :
    ∀ᶠ n in atTop, argmaxSet (θ n) = {b} := by
  have h1 : ∀ᶠ n in atTop, ∀ y, y ≠ b → θ n y < θ n b := by
    rw [eventually_all]
    intro y
    by_cases hy : y = b
    · exact Eventually.of_forall fun n h => absurd hy h
    · have hm : ℓ y < (ℓ y + ℓ b) / 2 := by linarith [hb y hy]
      have hm' : (ℓ y + ℓ b) / 2 < ℓ b := by linarith [hb y hy]
      filter_upwards [(hθ y).eventually (gt_mem_nhds hm), (hθ b).eventually (lt_mem_nhds hm')]
        with n h1 h2 using fun _ => h1.trans h2
  filter_upwards [h1] with n hn
  exact argmaxSet_eq_of_forall' (θ n) {b} (θ n b) (Finset.singleton_nonempty b)
    (fun x hx => by rw [Finset.mem_singleton.1 hx]) (fun x hx => hn x (by simpa using hx))

