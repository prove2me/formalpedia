-- Prove2me | solution 1 for TDudley.chain_projection_step_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:06:35.307933+00:00
-- url     : https://prove2.me/submissions/c03c6452-b4e2-4eaf-905b-914743c01d4f

import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Cases
import Definitions.hex_8f.hex_89.Def_SLT_TDudley
import Theorems.hex_b8.hex_11.Thm_TDudley_chain_projection_step
import Theorems.hex_77.hex_53.Thm_TDudley_chain_projection_mem

set_option autoImplicit false
open scoped BigOperators
open scoped Real
open scoped Nat
open scoped Classical
open scoped Pointwise
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric Real Topology
variable {α : Type*} [PseudoMetricSpace α]
open TDudley
namespace TDudley
theorem _root_.solution
  {α : Type*}
  {X : α → ℝ}
  {L : ℕ}
  {U : ℕ → Set α}
  (hU_finite : ∀ k, (U k).Finite)
  {pi_map : ℕ → α → α}
  (u : α) (hu : u ∈ U L)
  (h_chain : ∀ k < L, ∀ x ∈ U (k + 1), pi_map k x ∈ U k)
  (k : ℕ) (hk : k < L - 1)
  :
  |X (chain_projection L pi_map u (k + 2)) - X (chain_projection L pi_map u (k + 1))| ≤
  (⨆ z ∈ U (k + 2), |X z - X (pi_map (k + 1) z)|) := by
    rw [ show chain_projection L pi_map u ( k+2 ) = chain_projection L pi_map u ( k+2 ) from rfl, show chain_projection L pi_map u ( k+1 ) = pi_map ( k+1 ) ( chain_projection L pi_map u ( k+2 ) ) from ?_ ];
    · have h_chain_finite : chain_projection L pi_map u (k + 2) ∈ U (k + 2) := by
        apply chain_projection_mem;
        · assumption;
        · exact h_chain;
        · omega;
      refine' le_trans _ ( le_ciSup _ ( chain_projection L pi_map u ( k + 2 ) ) );
      · exact le_ciSup ⟨|X (chain_projection L pi_map u (k + 2)) - X (pi_map (k + 1) (chain_projection L pi_map u (k + 2)))|,
          Set.forall_mem_range.2 fun _ => le_rfl⟩ h_chain_finite;
      · obtain ⟨ M, hM ⟩ := Set.Finite.bddAbove ( Set.Finite.image ( fun z => |X z - X ( pi_map ( k + 1 ) z ) - 0| ) ( hU_finite ( k + 2 ) ) );
        refine' ⟨ Max.max M 1, Set.forall_mem_range.2 fun z => _ ⟩;
        rw [ @ciSup_eq_ite ]
        split_ifs with hz
        · exact le_trans (by simpa using hM ⟨z, hz, rfl⟩) (le_max_left _ _)
        · exact le_trans (by norm_num) (le_max_right _ _)
    · exact chain_projection_step L pi_map u ( k + 1 ) ( by omega )
end TDudley
