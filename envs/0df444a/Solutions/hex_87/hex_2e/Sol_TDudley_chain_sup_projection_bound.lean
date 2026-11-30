-- Prove2me | solution 1 for TDudley.chain_sup_projection_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:29:38.933292+00:00
-- url     : https://prove2.me/submissions/d51713c2-f5a1-4ad1-9b21-fdba359a31bf

import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Cases
import Definitions.hex_8f.hex_89.Def_SLT_TDudley
import Theorems.hex_e6.hex_ad.Thm_TDudley_chain_projection_bound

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
  {L : ℕ} (hL : 1 ≤ L)
  {U : ℕ → Set α}
  (hU_finite : ∀ k, (U k).Finite)
  {pi_map : ℕ → α → α}
  (h_chain : ∀ k < L, ∀ x ∈ U (k + 1), pi_map k x ∈ U k)
  :
  (⨆ u ∈ U L, |X u - X (chain_projection L pi_map u 1)|) ≤
  ∑ k ∈ Finset.range (L - 1), (⨆ z ∈ U (k + 2), |X z - X (pi_map (k + 1) z)|) := by
    by_contra h_contra;
    obtain ⟨u, hu⟩ : ∃ u ∈ U L, |X u - X (chain_projection L pi_map u 1)| > ∑ k ∈ Finset.range (L - 1), (⨆ z ∈ U (k + 2), |X z - X (pi_map (k + 1) z)|) := by
      push Not at h_contra;
      have h_nonempty : (U L).Nonempty := by
        by_contra h_empty
        rw [Set.not_nonempty_iff_eq_empty.mp h_empty] at h_contra
        simp at h_contra
        exact not_lt_of_ge (Finset.sum_nonneg fun _ _ => Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => abs_nonneg _) h_contra
      haveI : Nonempty α := ⟨h_nonempty.some⟩
      haveI : Nonempty (U L) := Set.Nonempty.to_subtype h_nonempty
      let f : U L → ℝ := fun u => |X u - X (chain_projection L pi_map u 1)|
      have h_bdd : BddAbove (Set.range f) := by
        letI : Fintype (U L) := Set.Finite.fintype (hU_finite L)
        exact Finite.bddAbove_range f
      have h_empty_le : sSup (∅ : Set ℝ) ≤ ⨆ u : U L, f u := by
        rw [Real.sSup_empty]
        have h_nonneg : 0 ≤ f ⟨h_nonempty.some, h_nonempty.choose_spec⟩ := by
          simp [f]
        exact le_trans h_nonneg (le_ciSup h_bdd ⟨h_nonempty.some, h_nonempty.choose_spec⟩)
      have hciSup : (⨆ u : U L, f u) = ⨆ u ∈ U L, |X u - X (chain_projection L pi_map u 1)| := by
        simpa [f] using (ciSup_subtype_fun (s := U L) (f := fun u => |X u - X (chain_projection L pi_map u 1)|) h_bdd h_empty_le)
      have h_contra' : ∑ k ∈ Finset.range (L - 1), ⨆ z ∈ U (k + 2), |X z - X (pi_map (k + 1) z)| < ⨆ u : U L, f u := by
        rw [hciSup]
        exact h_contra
      obtain ⟨u, hu⟩ := exists_lt_of_lt_ciSup h_contra'
      exact ⟨u, u.2, hu⟩
    exact hu.2.not_ge ( chain_projection_bound hL hU_finite u hu.1 h_chain )
end TDudley
