-- Prove2me | solution 1 for AvramDividend.Classical.avram_a07_jump_remainders_uniform_finite_tail
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T12:44:30.985055+00:00
-- url     : https://prove2.me/submissions/f84c111e-5d1c-45e7-9987-1d1db813c9a8

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith
open Set Filter
open scoped Topology
noncomputable section

theorem solution {ι : Type*} (J : ι → ℝ) (K : ℝ)
    (hJ : Summable (fun t => (J t)^2)) (hK : 0 ≤ K) :
    ∀ ε : ℝ, 0 < ε → ∃ A : Finset ι, ∀ B : Finset ι, A ⊆ B →
      ∀ R : ι → ℝ, (∀ t, |R t| ≤ K*(J t)^2) →
        Summable R ∧ |(∑' t, R t) - ∑ t ∈ B, R t| < ε := by
  classical
  intro ε hε
  have hu : Summable (fun t => K*(J t)^2) := hJ.mul_left K
  have ht := (tendsto_order.1 (tendsto_tsum_compl_atTop_zero
    (fun t => K*(J t)^2))).2 ε hε
  obtain ⟨A,hA⟩ := eventually_atTop.mp ht
  refine ⟨A, fun B hB R hR => ?_⟩
  have hnorm : Summable (fun t => ‖R t‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun t => by simpa [Real.norm_eq_abs] using hR t) hu
  have hs : Summable R := hnorm.of_norm
  refine ⟨hs, ?_⟩
  have htail : (∑' t : ↥(B : Set ι)ᶜ, K*(J t)^2) < ε := hA B hB
  rw [← hs.sum_add_tsum_subtype_compl B, add_sub_cancel_left]
  rw [← Real.norm_eq_abs]
  exact lt_of_le_of_lt
    ((norm_tsum_le_tsum_norm (hnorm.subtype _)).trans
      ((hnorm.subtype _).tsum_le_tsum
        (fun t => by simpa [Real.norm_eq_abs] using hR t) (hu.subtype _))) htail
