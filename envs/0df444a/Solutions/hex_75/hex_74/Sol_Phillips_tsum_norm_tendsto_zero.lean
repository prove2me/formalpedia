-- Prove2me | solution 1 for Phillips.tsum_norm_tendsto_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:15:47.676005+00:00
-- url     : https://prove2.me/submissions/df212a12-e10f-4f81-856b-c9030938ee98

module
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Instances.Nat
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Definitions.hex_3c.hex_0e.Def_ALCS_Background_Phillips
public import Theorems.hex_52.hex_7c.Thm_Phillips_finite_sum_eventually_small

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Filter
open scoped BigOperators Topology
set_option maxHeartbeats 800000
open Phillips
open Filter
open scoped BigOperators Topology
variable {𝕜 : Type*} [RCLike 𝕜]
namespace Phillips
theorem _root_.solution
    (μ : ℕ → (Linfty 𝕜 →L[𝕜] 𝕜))
    (hμ : ∀ a : Linfty 𝕜, Tendsto (fun n => μ n a) atTop (𝓝 0)) :
    Tendsto (fun n => ∑' k : ℕ, ‖μ n (e k)‖) atTop (𝓝 (0 : ℝ)) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N, hN⟩ := finite_sum_eventually_small μ hμ (ε / 2) (by positivity)
  refine ⟨N, ?_⟩
  intro n hn
  have hnonneg : 0 ≤ ∑' k : ℕ, ‖μ n (e k)‖ :=
    tsum_nonneg (fun _ => norm_nonneg _)
  have hupper : (∑' k : ℕ, ‖μ n (e k)‖) ≤ ε / 2 :=
    Real.tsum_le_of_sum_le (fun _ => norm_nonneg _)
      (fun s => le_of_lt (hN n hn s))
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hnonneg]
  linarith only [hε, hupper]
end Phillips
