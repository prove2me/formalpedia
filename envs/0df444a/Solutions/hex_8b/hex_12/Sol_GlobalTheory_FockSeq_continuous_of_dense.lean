-- Prove2me | solution 1 for GlobalTheory.FockSeq.continuous_of_dense
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T21:39:36.44402+00:00
-- url     : https://prove2.me/submissions/19926ba4-d125-46b2-a3dd-6f41db179411

import Mathlib
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_91.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousOfDense

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockSeq
open MvPolynomial GlobalTheory.FockAlg
variable {σ : Type}
variable [DecidableEq σ]
namespace GlobalTheory.FockSeq
theorem _root_.solution {G H : Type*} [TopologicalSpace G] [NormedAddCommGroup H] [NormedSpace ℂ H]
    (π : G → H →L[ℂ] H) (hπ : ∀ g x, ‖π g x‖ = ‖x‖) {S : Set H} (hS : Dense S)
    (h : ∀ x ∈ S, Continuous fun g => π g x) (x : H) : Continuous fun g => π g x := by
  rw [continuous_iff_continuousAt]
  intro g₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨y, hyS, hxy⟩ := Metric.mem_closure_iff.1 (hS x) (ε / 3) (by positivity)
  have hy := (h y hyS).continuousAt (x := g₀)
  rw [ContinuousAt, Metric.tendsto_nhds] at hy
  have hd : ∀ g, dist (π g x) (π g y) = dist x y := fun g => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, hπ]
  filter_upwards [hy (ε / 3) (by positivity)] with g hg
  have h₁ := hd g
  have h₂ := hd g₀
  rw [dist_comm] at h₂
  calc dist (π g x) (π g₀ x)
      ≤ dist (π g x) (π g y) + dist (π g y) (π g₀ y) + dist (π g₀ y) (π g₀ x) :=
        dist_triangle4 _ _ _ _
    _ < ε := by rw [h₁, h₂]; linarith
end GlobalTheory.FockSeq
