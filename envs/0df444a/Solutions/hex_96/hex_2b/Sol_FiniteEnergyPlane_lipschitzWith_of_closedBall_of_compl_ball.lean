-- Prove2me | solution 1 for FiniteEnergyPlane.lipschitzWith_of_closedBall_of_compl_ball
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-27T17:17:08.131424+00:00
-- url     : https://prove2.me/submissions/74302016-e8c2-402a-9559-7721db8a3276

import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Topology.Order.IntermediateValue



namespace FiniteEnergyPlane

open Metric
open scoped NNReal

/-- A map on a real normed space that is `K`-Lipschitz on a closed ball and `K`-Lipschitz on the
complement of the corresponding open ball is `K`-Lipschitz everywhere. -/
theorem lipschitzWith_of_closedBall_of_compl_ball_aux {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [PseudoMetricSpace F] {f : E → F} {K : ℝ≥0} (c : E) (r : ℝ)
    (h₁ : LipschitzOnWith K f (closedBall c r)) (h₂ : LipschitzOnWith K f (ball c r)ᶜ) :
    LipschitzWith K f := by
  -- the key case: `x` in the closed ball, `y` outside it
  have key : ∀ x y, x ∈ closedBall c r → y ∉ closedBall c r →
      dist (f x) (f y) ≤ K * dist x y := by
    intro x y hx hy
    set γ : ℝ → E := fun t => x + t • (y - x)
    have hγ : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have hg : ContinuousOn (fun t => dist (γ t) c) (Set.Icc 0 1) :=
      (hγ.dist continuous_const).continuousOn
    have h0 : dist (γ 0) c ≤ r := by simpa [γ] using hx
    have h1 : r ≤ dist (γ 1) c := by
      simp only [γ, one_smul, add_sub_cancel]
      simp only [mem_closedBall, not_le] at hy
      exact hy.le
    obtain ⟨t, ht, hrt⟩ := intermediate_value_Icc (zero_le_one' ℝ) hg ⟨h0, h1⟩
    set m := γ t
    have hm_seg : m ∈ segment ℝ x y := by
      refine ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, ?_⟩
      simp only [m, γ, smul_sub, sub_smul, one_smul]
      abel
    have hm1 : m ∈ closedBall c r := by rw [mem_closedBall]; exact hrt.le
    have hm2 : m ∈ (ball c r)ᶜ := by rw [Set.mem_compl_iff, mem_ball, not_lt]; exact hrt.ge
    have hy2 : y ∈ (ball c r)ᶜ := by
      simp only [mem_closedBall, not_le] at hy
      simp [mem_ball, hy.le]
    calc dist (f x) (f y) ≤ dist (f x) (f m) + dist (f m) (f y) := dist_triangle _ _ _
      _ ≤ K * dist x m + K * dist m y := add_le_add (h₁.dist_le_mul x hx m hm1)
          (h₂.dist_le_mul m hm2 y hy2)
      _ = K * dist x y := by rw [← mul_add, dist_add_dist_of_mem_segment hm_seg]
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  by_cases hx : x ∈ closedBall c r <;> by_cases hy : y ∈ closedBall c r
  · exact h₁.dist_le_mul x hx y hy
  · exact key x y hx hy
  · rw [dist_comm, dist_comm x]; exact key y x hy hx
  · have hx' : x ∈ (ball c r)ᶜ := fun h => hx (ball_subset_closedBall h)
    have hy' : y ∈ (ball c r)ᶜ := fun h => hy (ball_subset_closedBall h)
    exact h₂.dist_le_mul x hx' y hy'

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric
open scoped NNReal

theorem solution {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [PseudoMetricSpace F] {f : E → F} {K : ℝ≥0} (c : E) (r : ℝ)
    (h₁ : LipschitzOnWith K f (closedBall c r)) (h₂ : LipschitzOnWith K f (ball c r)ᶜ) :
    LipschitzWith K f :=
  lipschitzWith_of_closedBall_of_compl_ball_aux c r h₁ h₂
