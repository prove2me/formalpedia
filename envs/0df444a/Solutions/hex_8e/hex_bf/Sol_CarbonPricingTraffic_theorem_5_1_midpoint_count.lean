-- Prove2me | solution 1 for CarbonPricingTraffic.theorem_5_1_midpoint_count
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:23:43.980472+00:00
-- url     : https://prove2.me/submissions/8bc893a5-9f1f-41f1-9265-3f1ca65e36b6

import Mathlib
import Definitions.hex_6b.hex_16.Def_CarbonPricingTraffic_EdgeStatePoly
import Theorems.hex_cc.hex_48.Thm_CarbonPricingTraffic_lemma_5_3
import Theorems.hex_40.hex_05.Thm_CarbonPricingTraffic_edge_state_count

namespace CarbonPricingTraffic.MC51

open PANetwork

theorem own_interval (N : PANetwork) (hN : N.WellFormed) (t : ℝ) (ht : 0 ≤ t) (x : N.PFlow)
    (hx : x ∈ N.WEq hN t) :
    t ∈ N.stateInterval hN (N.activeSupport x t) (N.activeParts x) := by
  obtain ⟨π, _, hπ⟩ := (lemma_5_3 N hN (N.activeSupport x t) (N.activeParts x)).2.2 t ht x hx
  exact ⟨x, π, hπ⟩

theorem main (N : PANetwork) (hN : N.WellFormed) (m : ℕ) (t : Fin m → ℝ)
    (ht : ∀ j, 0 ≤ t j) (x : Fin m → N.PFlow) (hx : ∀ j, x j ∈ N.WEq hN (t j))
    (hnew : ∀ j k : Fin m, k < j →
      t j ∉ N.stateInterval hN (N.activeSupport (x k) (t k)) (N.activeParts (x k))) :
    Function.Injective (fun j => N.edgeState (x j) (t j)) ∧
      m ≤ 2 ^ (N.nI * N.nE) * (N.K + 1) ^ N.nE := by
  have key : ∀ j k : Fin m, k < j → N.edgeState (x j) (t j) ≠ N.edgeState (x k) (t k) := by
    intro j k hkj heq
    have h1 := own_interval N hN (t j) (ht j) (x j) (hx j)
    have h2 := hnew j k hkj
    simp only [PANetwork.edgeState, Prod.mk.injEq] at heq
    rw [heq.1, heq.2] at h1
    exact h2 h1
  have hinj : Function.Injective (fun j => N.edgeState (x j) (t j)) := by
    intro j k hjk
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact key k j h hjk.symm
    · exact key j k h hjk
  refine ⟨hinj, ?_⟩
  obtain ⟨hfin, hcard⟩ := edge_state_count N hN
  have hsub : Set.range (fun j => N.edgeState (x j) (t j)) ⊆
      {st | ∃ s : ℝ, 0 ≤ s ∧ ∃ y ∈ N.WEq hN s, st = N.edgeState y s} := by
    rintro _ ⟨j, rfl⟩
    exact ⟨t j, ht j, x j, hx j, rfl⟩
  have h1 := Set.ncard_le_ncard hsub hfin
  have h2 : (Set.range (fun j => N.edgeState (x j) (t j))).ncard = m := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  omega

end CarbonPricingTraffic.MC51

open CarbonPricingTraffic in
theorem solution (N : PANetwork) (hN : N.WellFormed) (m : ℕ) (t : Fin m → ℝ)
    (ht : ∀ j, 0 ≤ t j) (x : Fin m → N.PFlow) (hx : ∀ j, x j ∈ N.WEq hN (t j))
    (hnew : ∀ j k : Fin m, k < j →
      t j ∉ N.stateInterval hN (N.activeSupport (x k) (t k)) (N.activeParts (x k))) :
    Function.Injective (fun j => N.edgeState (x j) (t j)) ∧
      m ≤ 2 ^ (N.nI * N.nE) * (N.K + 1) ^ N.nE :=
  CarbonPricingTraffic.MC51.main N hN m t ht x hx hnew
