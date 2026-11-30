-- Prove2me | solution 1 for Phillips.tsum_abs_tendsto_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:18:24.872823+00:00
-- url     : https://prove2.me/submissions/8e27dfff-cfe9-43de-ab88-8efc645c4f35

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
public import Theorems.hex_05.hex_f9.Thm_Phillips_chi_apply
public import Theorems.hex_19.hex_aa.Thm_Phillips_e_apply
public import Theorems.hex_75.hex_74.Thm_Phillips_tsum_norm_tendsto_zero
attribute [local simp] Phillips.chi_apply
attribute [local simp] Phillips.e_apply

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
    (μ : ℕ → (Linfty ℝ →L[ℝ] ℝ))
    (hμ : ∀ a : Linfty ℝ, Tendsto (fun n => μ n a) atTop (𝓝 0)) :
    Tendsto (fun n => ∑' k : ℕ, |μ n (e k)|) atTop (𝓝 (0 : ℝ)) := by
  simpa only [Real.norm_eq_abs] using tsum_norm_tendsto_zero μ hμ
end Phillips
