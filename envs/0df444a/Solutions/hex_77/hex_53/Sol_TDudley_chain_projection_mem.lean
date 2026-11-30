-- Prove2me | solution 1 for TDudley.chain_projection_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:41:14.125487+00:00
-- url     : https://prove2.me/submissions/49fd3d95-4559-4056-abde-7b8bdc98a040

import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Cases
import Definitions.hex_8f.hex_89.Def_SLT_TDudley
import Theorems.hex_b8.hex_11.Thm_TDudley_chain_projection_step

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
theorem _root_.solution {α : Type*} {U : ℕ → Set α} (L : ℕ) (pi_map : ℕ → α → α) (u : α)
  (hu : u ∈ U L)
  (h_map : ∀ k < L, ∀ x ∈ U (k + 1), pi_map k x ∈ U k)
  (k : ℕ) (hk : k ≤ L) :
  chain_projection L pi_map u k ∈ U k := by
    
    induction' h : L - k with m ih generalizing k u;
    · have hk_eq : k = L := by omega
      subst hk_eq
      simpa [chain_projection] using hu
    · rw [ Nat.sub_eq_iff_eq_add ] at h <;> try linarith;
      convert h_map k ( by linarith ) _ ( ih u hu ( k + 1 ) ( by linarith ) ( by omega ) ) using 1;
      exact chain_projection_step L pi_map u k ( by linarith )
end TDudley
