-- Prove2me | solution 1 for Phillips.uniform
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:15:36.697855+00:00
-- url     : https://prove2.me/submissions/1eae54ec-6cdb-457c-8f8a-971b22a88db3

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
public import Theorems.hex_0e.hex_7f.Thm_Phillips_norm_diagonal_tendsto_zero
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
open scoped Topology
variable {𝕜 : Type*} [RCLike 𝕜]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
namespace Phillips
theorem _root_.solution
    (S : Linfty 𝕜 →L[𝕜] X)
    (T : ℝ → (X →L[𝕜] X))
    (hT : ∀ x : X,
      Tendsto (fun s : ℝ => T s x)
        (nhdsWithin 0 (Set.Ici 0)) (𝓝 x))
    (t : ℕ → ℝ)
    (ht_nonneg : ∀ n : ℕ, 0 ≤ t n)
    (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto
      (fun n =>
        ‖(T (t n) - ContinuousLinearMap.id 𝕜 X) (S (e n))‖)
      atTop (𝓝 0) := by
  have htWithin :
      Tendsto t atTop (nhdsWithin (0 : ℝ) (Set.Ici 0)) :=
    tendsto_nhdsWithin_iff.2
      ⟨ht, Filter.Eventually.of_forall (fun n => ht_nonneg n)⟩

  refine norm_diagonal_tendsto_zero
    (fun n => (T (t n) - ContinuousLinearMap.id 𝕜 X).comp S) ?_
  intro a

  have hTa :
      Tendsto (fun n => T (t n) (S a)) atTop (𝓝 (S a)) :=
    (hT (S a)).comp htWithin

  change Tendsto (fun n => T (t n) (S a) - S a) atTop (𝓝 0)
  simpa only [sub_self] using
    (hTa.sub
      (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => S a) atTop (𝓝 (S a))))
end Phillips
