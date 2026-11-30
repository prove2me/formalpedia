-- Prove2me | solution 1 for Phillips.full
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:18:22.055258+00:00
-- url     : https://prove2.me/submissions/a601cd66-a2f2-4014-b26e-83b420655ab4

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
public import Theorems.hex_de.hex_21.Thm_Phillips_summable_norm_eval
public import Theorems.hex_75.hex_74.Thm_Phillips_tsum_norm_tendsto_zero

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
    (∀ n : ℕ, Summable (fun k : ℕ => ‖μ n (e k)‖)) ∧
      Tendsto (fun n => ∑' k : ℕ, ‖μ n (e k)‖) atTop (𝓝 (0 : ℝ)) ∧
      Tendsto (fun n => μ n (e n)) atTop (𝓝 0) := by
  have hs (n : ℕ) := summable_norm_eval (μ n)
  have ht := tsum_norm_tendsto_zero μ hμ
  refine ⟨hs, ht, ?_⟩
  refine squeeze_zero_norm (a := fun n => ∑' k : ℕ, ‖μ n (e k)‖) ?_ ht
  intro n
  exact (hs n).le_tsum n (fun _ _ => norm_nonneg _)
end Phillips
