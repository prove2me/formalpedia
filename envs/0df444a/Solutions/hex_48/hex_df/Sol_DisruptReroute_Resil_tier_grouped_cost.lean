-- Prove2me | solution 1 for DisruptReroute.Resil.tier_grouped_cost
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:28:04.823429+00:00
-- url     : https://prove2.me/submissions/1391084e-c0a8-4320-b33f-c18381c4e219

import Definitions.hex_fa.hex_c2.Def_DisruptReroute_Resil_Risk
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset

open DisruptReroute.Resil
open scoped BigOperators

theorem solution {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (R : RiskData N M) (O : OrderNetwork N M) (tier : Fin N → ℕ)
    (hTier : IsTiered O tier) (c : Fin N → ℝ) (θ : ℝ)
    (hθ : AssumptionTwoOne O tier θ) :
    (∑ i, zetaI R O c θ i) = groupedCost R O c θ := by
  classical
  have hsum (m : ℕ) :
      (∑ i, sigmaSw O (D0 R O c θ) θ m i) = tierT R O c θ m := by
    let X := D0 R O c θ
    let L := affectedBuyers R O c θ m
    have hsigma (i : Fin N) :
        sigmaSw O X θ m i =
          if i ∈ L then (∑ k ∈ X, O.order m k i) - θ else 0 := by
      by_cases hi : i ∈ L
      · obtain ⟨k, hk, hpos⟩ : ∃ k ∈ X, 0 < O.order m k i := by
          simpa [L, affectedBuyers, X] using hi
        have hti : tier i - 1 = m := by
          rw [(hTier.2.1 m k i hpos).2]
          simp
        have hsup : k ∈ suppliers O tier i := by
          simp [suppliers, hti, hpos]
        have hbound : θ ≤ O.order m k i := by
          simpa [hti] using hθ.2 i k hsup
        have hle : O.order m k i ≤ ∑ j ∈ X, O.order m j i :=
          Finset.single_le_sum (fun j _ => O.order_nonneg m j i) hk
        rw [if_pos hi]
        exact max_eq_right (sub_nonneg.mpr (hbound.trans hle))
      · have hzero : (∑ k ∈ X, O.order m k i) = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          apply le_antisymm
          · apply le_of_not_gt
            intro hpos
            exact hi (by simp [L, affectedBuyers]; exact ⟨k, hk, hpos⟩)
          · exact O.order_nonneg m k i
        rw [if_neg hi]
        change max 0 ((∑ k ∈ X, O.order m k i) - θ) = 0
        rw [hzero]
        exact max_eq_left (by linarith [hθ.1])
    calc
      (∑ i, sigmaSw O (D0 R O c θ) θ m i) =
          ∑ i, if i ∈ L then (∑ k ∈ X, O.order m k i) - θ else 0 := by
        exact Finset.sum_congr rfl (fun i _ => hsigma i)
      _ = ∑ i ∈ L, ((∑ k ∈ X, O.order m k i) - θ) := by simp
      _ = tierT R O c θ m := by
        simp [tierT, Finset.sum_sub_distrib, nsmul_eq_mul, L, X]
  unfold zetaI groupedCost
  simp_rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  rw [← Finset.sum_mul, hsum m]
