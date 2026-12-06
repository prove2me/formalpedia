-- Prove2me | solution 1 for LPAllocRM.accepted_lpPolicy
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T23:41:59.476778+00:00
-- url     : https://prove2.me/submissions/036c404e-a7cf-4d3f-88d6-79fac8220985

import Mathlib
import Definitions.hex_39.hex_30.Def_LPAllocRM_IsArrivalPath
import Definitions.hex_6c.hex_85.Def_LPAllocRM_accepted
import Definitions.hex_49.hex_f0.Def_LPAllocRM_lpPolicy

namespace LPAllocRM

theorem nrb_le_arrivalTime {n : ℕ} {τ : ℝ} {d : ℝ → Fin n → ℕ} (hd : IsArrivalPath τ d)
    (j : Fin n) (i : ℕ) (hi1 : 1 ≤ i) (hi : i ≤ d τ j) : i ≤ d (arrivalTime d j i) j := by
  obtain ⟨h0, -, hrc, -, -⟩ := hd
  have hne : ({t : ℝ | i ≤ d t j}).Nonempty := ⟨τ, hi⟩
  have hbdd : BddBelow {t : ℝ | i ≤ d t j} := by
    refine ⟨0, fun t ht => ?_⟩
    by_contra hlt
    have := h0 t (le_of_lt (not_le.mp hlt))
    simp only [Set.mem_ofPred_eq, this, Pi.zero_apply] at ht
    omega
  obtain ⟨ε, hε, hconst⟩ := hrc (arrivalTime d j i)
  obtain ⟨t, ht, htlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sInf {t : ℝ | i ≤ d t j}) hε)
  have hle : arrivalTime d j i ≤ t := csInf_le hbdd ht
  have := hconst t ⟨hle, htlt⟩
  simp only [Set.mem_ofPred_eq] at ht
  rw [this] at ht
  exact ht

theorem lpa_arrival_le {n : ℕ} {τ : ℝ} {d : ℝ → Fin n → ℕ} (hd : IsArrivalPath τ d)
    (j : Fin n) (i : ℕ) (hi1 : 1 ≤ i) : d (arrivalTime d j i) j ≤ i := by
  obtain ⟨h0, hmono, -, -, hsimple⟩ := hd
  set T := arrivalTime d j i with hT
  have hbdd : BddBelow {t : ℝ | i ≤ d t j} := by
    refine ⟨0, fun t ht => ?_⟩
    by_contra hlt
    have := h0 t (le_of_lt (not_le.mp hlt))
    simp only [Set.mem_ofPred_eq, this, Pi.zero_apply] at ht
    omega
  obtain ⟨ε, hε, hsum⟩ := hsimple T
  set s := T - ε / 2
  have hs : s ∈ Set.Ioo (T - ε) T := ⟨by simp only [s]; linarith, by simp only [s]; linarith⟩
  have hsj : d s j < i := by
    by_contra hge
    have : T ≤ s := csInf_le hbdd (not_lt.mp hge)
    linarith [hs.2]
  have hst : s ≤ T := hs.2.le
  have hle : ∀ l, d s l ≤ d T l := fun l => hmono hst l
  have h1 := hsum s hs
  have hsplit : ∀ e : Fin n → ℕ, ∑ l, e l = e j + ∑ l ∈ Finset.univ.erase j, e l := fun e =>
    (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
  have h2 : ∑ l ∈ Finset.univ.erase j, d s l ≤ ∑ l ∈ Finset.univ.erase j, d T l :=
    Finset.sum_le_sum fun l _ => hle l
  rw [hsplit (d T), hsplit (d s)] at h1
  omega

theorem lpa_accepted_eq {n : ℕ} {τ : ℝ} {d : ℝ → Fin n → ℕ} (hd : IsArrivalPath τ d)
    (y : Fin n → ℝ) (j : Fin n) : accepted τ (lpPolicy y) d j = min (d τ j) ⌊y j⌋₊ := by
  have hset : (Finset.Icc 1 (d τ j)).filter
      (fun i => lpPolicy y (arrivalTime d j i) (fun s => d s.1) j = true) =
      Finset.Icc 1 (min (d τ j) ⌊y j⌋₊) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, lpPolicy, decide_eq_true_eq, le_min_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have h4 := nrb_le_arrivalTime hd j i h1 h2
      have h5 : (i : ℝ) ≤ y j := le_trans (by exact_mod_cast h4) h3
      exact ⟨h1, h2, (Nat.le_floor_iff' (by omega)).mpr h5⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, h2⟩, ?_⟩
      have h4 := lpa_arrival_le hd j i h1
      have h5 : (i : ℝ) ≤ y j := (Nat.le_floor_iff' (by omega)).mp h3
      exact le_trans (by exact_mod_cast h4) h5
  unfold accepted
  rw [hset, Nat.card_Icc, Nat.add_sub_cancel]

end LPAllocRM

open LPAllocRM in
theorem solution {n : ℕ} (τ : ℝ) (d : ℝ → Fin n → ℕ) (hd : IsArrivalPath τ d)
    (y : Fin n → ℝ) (j : Fin n) :
    accepted τ (lpPolicy y) d j = min (d τ j) ⌊y j⌋₊ :=
  lpa_accepted_eq hd y j
