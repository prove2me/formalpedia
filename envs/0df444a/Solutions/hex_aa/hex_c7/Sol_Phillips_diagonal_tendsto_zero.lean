-- Prove2me | solution 1 for Phillips.diagonal_tendsto_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:13:09.90788+00:00
-- url     : https://prove2.me/submissions/f5e87ab3-2e40-46f5-839b-cefc5a131f01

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
public import Theorems.hex_62.hex_19.Thm_Phillips_diagonal_of_indicator_tendsto

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Filter
open scoped BigOperators Topology
set_option maxHeartbeats 800000
open Phillips
attribute [local instance] Classical.propDecidable
variable {𝕜 : Type*} [RCLike 𝕜]
namespace Phillips
theorem _root_.solution
    (μ : ℕ → (Linfty 𝕜 →L[𝕜] 𝕜))
    (hμ : ∀ a : Linfty 𝕜, Tendsto (fun n => μ n a) atTop (𝓝 0)) :
    Tendsto (fun n => μ n (e n)) atTop (𝓝 0) :=
  diagonal_of_indicator_tendsto μ (fun S => hμ (chi S))
end Phillips
