-- Prove2me | solution 1 for MatchingDelays.Linear.offline_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-18T13:59:53.383483+00:00
-- url     : https://prove2.me/submissions/5d859a08-3d9d-4515-b25b-79a46fc7585f

import Mathlib
import Definitions.hex_2a.hex_ad.Def_MatchingDelays_Linear_Instance

set_option autoImplicit false
open scoped BigOperators
open Classical
noncomputable section

open MatchingDelays.Linear

namespace SolAux

variable {n : ℕ} {X : Type*} [MetricSpace X]

/-- The canonical pairing `{(0,1),(2,3),…}`. -/
def M0 (n : ℕ) : Finset Edge := (Finset.range (n / 2)).image (fun i => (2 * i, 2 * i + 1))

lemma mem_endpoints {u : ℕ} {e : Edge} : u ∈ endpoints e ↔ u = e.1 ∨ u = e.2 := by
  simp [endpoints]

lemma mem_M0 {n : ℕ} {e : Edge} : e ∈ M0 n ↔ ∃ i, i < n / 2 ∧ e = (2 * i, 2 * i + 1) := by
  simp [M0, eq_comm]

lemma isPairing_M0 (n : ℕ) (hn : ValidSize n) : IsPairing n (M0 n) := by
  obtain ⟨hn2, hne⟩ := hn
  obtain ⟨m, hm⟩ := hne
  have hnm : n / 2 = m := by omega
  constructor
  · intro e he
    rw [mem_M0] at he
    obtain ⟨i, hi, rfl⟩ := he
    simp only [allPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨⟨by omega, by omega⟩, by omega⟩
  · intro u hu
    rw [Finset.mem_range] at hu
    refine ⟨(2 * (u / 2), 2 * (u / 2) + 1), ⟨?_, ?_⟩, ?_⟩
    · rw [mem_M0]; exact ⟨u / 2, by omega, rfl⟩
    · rw [mem_endpoints]; omega
    · rintro e ⟨he, hue⟩
      rw [mem_M0] at he
      obtain ⟨i, hi, rfl⟩ := he
      rw [mem_endpoints] at hue
      simp only at hue ⊢
      have : i = u / 2 := by omega
      simp [this]

/-- The earliest feasible schedule. -/
def T0 (I : Instance n X) : Edge → ℝ := fun e => max (arrival I e.1) (arrival I e.2)

lemma feasible_T0 (I : Instance n X) (M : Finset Edge) : FeasibleTimes I M (T0 I) := by
  intro e _; exact le_refl _

lemma arrival_nonneg (I : Instance n X) (u : ℕ) : 0 ≤ arrival I u := by
  unfold arrival
  split
  · exact I.nonnegative _
  · exact le_refl 0

lemma spatial_nonneg (I : Instance n X) (u v : ℕ) : 0 ≤ spatial I u v := by
  unfold spatial
  split
  · split
    · exact dist_nonneg
    · exact le_refl 0
  · exact le_refl 0

lemma scheduleCost_T0 (I : Instance n X) (M : Finset Edge) :
    scheduleCost I M (T0 I) = pairingCost I M := by
  unfold scheduleCost pairingCost
  refine Finset.sum_congr rfl ?_
  intro e _
  unfold requestDist T0
  rcases le_total (arrival I e.1) (arrival I e.2) with h | h
  · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
  · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring

lemma pairingCost_le_scheduleCost (I : Instance n X) (M : Finset Edge) (T : Edge → ℝ)
    (hT : FeasibleTimes I M T) : pairingCost I M ≤ scheduleCost I M T := by
  unfold scheduleCost pairingCost
  refine Finset.sum_le_sum ?_
  intro e he
  have h := hT e he
  unfold requestDist
  rcases le_total (arrival I e.1) (arrival I e.2) with h' | h'
  · rw [max_eq_right h'] at h
    rw [abs_of_nonpos (by linarith)]; linarith
  · rw [max_eq_left h'] at h
    rw [abs_of_nonneg (by linarith)]; linarith

lemma scheduleCost_nonneg (I : Instance n X) (M : Finset Edge) (T : Edge → ℝ)
    (hT : FeasibleTimes I M T) : 0 ≤ scheduleCost I M T := by
  unfold scheduleCost
  refine Finset.sum_nonneg ?_
  intro e he
  have h := hT e he
  have h1 : arrival I e.1 ≤ T e := le_trans (le_max_left _ _) h
  have h2 : arrival I e.2 ≤ T e := le_trans (le_max_right _ _) h
  have := spatial_nonneg I e.1 e.2
  linarith

lemma pairings_finite (n : ℕ) : {M : Finset Edge | IsPairing n M}.Finite := by
  have : {M : Finset Edge | IsPairing n M} ⊆ ↑((allPairs (Finset.range n)).powerset) := by
    intro M hM
    simpa [Finset.mem_powerset] using hM.1
  exact Set.Finite.subset (Finset.finite_toSet _) this

lemma pairingCosts_finite (I : Instance n X) : (pairingCosts I).Finite := by
  have : pairingCosts I ⊆ (fun M => pairingCost I M) '' {M : Finset Edge | IsPairing n M} := by
    rintro c ⟨M, hM, rfl⟩
    exact ⟨M, hM, rfl⟩
  exact Set.Finite.subset (Set.Finite.image _ (pairings_finite n)) this

end SolAux

open SolAux

theorem solution {n : ℕ} {X : Type*} [MetricSpace X] (I : Instance n X) (hn : ValidSize n) :
    offlineOpt I = pairingOpt I ∧
    (timedCosts I).Nonempty ∧ BddBelow (timedCosts I) ∧
    (∃ M T, IsPairing n M ∧ FeasibleTimes I M T ∧ scheduleCost I M T = offlineOpt I) ∧
    (∃ M, IsPairing n M ∧ pairingCost I M = pairingOpt I) := by
  have hP0 : IsPairing n (M0 n) := isPairing_M0 n hn
  have hpcne : (pairingCosts I).Nonempty := ⟨pairingCost I (M0 n), M0 n, hP0, rfl⟩
  have hpcfin : (pairingCosts I).Finite := pairingCosts_finite I
  have hpcbdd : BddBelow (pairingCosts I) := hpcfin.bddBelow
  have htcne : (timedCosts I).Nonempty :=
    ⟨scheduleCost I (M0 n) (T0 I), M0 n, T0 I, hP0, feasible_T0 I _, rfl⟩
  have htcbdd : BddBelow (timedCosts I) := by
    refine ⟨0, ?_⟩
    rintro c ⟨M, T, _, hT, rfl⟩
    exact scheduleCost_nonneg I M T hT
  have hsub : pairingCosts I ⊆ timedCosts I := by
    rintro c ⟨M, hM, rfl⟩
    exact ⟨M, T0 I, hM, feasible_T0 I _, (scheduleCost_T0 I M).symm⟩
  have hle : offlineOpt I ≤ pairingOpt I :=
    csInf_le_csInf htcbdd hpcne hsub
  have hge : pairingOpt I ≤ offlineOpt I := by
    refine le_csInf htcne ?_
    rintro c ⟨M, T, hM, hT, rfl⟩
    exact le_trans (csInf_le hpcbdd ⟨M, hM, rfl⟩) (pairingCost_le_scheduleCost I M T hT)
  have heq : offlineOpt I = pairingOpt I := le_antisymm hle hge
  have hmem : pairingOpt I ∈ pairingCosts I := hpcne.csInf_mem hpcfin
  obtain ⟨Mstar, hMstar, hcost⟩ := hmem
  refine ⟨heq, htcne, htcbdd, ⟨Mstar, T0 I, hMstar, feasible_T0 I _, ?_⟩, ⟨Mstar, hMstar, hcost.symm⟩⟩
  rw [scheduleCost_T0 I Mstar, heq, hcost]
