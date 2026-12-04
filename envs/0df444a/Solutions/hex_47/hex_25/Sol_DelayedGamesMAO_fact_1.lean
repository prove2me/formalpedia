-- Prove2me | solution 1 for DelayedGamesMAO.fact_1
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T03:03:33.231295+00:00
-- url     : https://prove2.me/submissions/70890954-0fba-459b-a923-f71675ad2cec

import Mathlib
import Definitions.hex_a4.hex_d8.Def_DelayedGamesMAO_observed
import Definitions.hex_75.hex_64.Def_DelayedGamesMAO_newObs
import Definitions.hex_ad.hex_65.Def_DelayedGamesMAO_q
import Definitions.hex_c2.hex_67.Def_DelayedGamesMAO_sigma
import Definitions.hex_ec.hex_f7.Def_DelayedGamesMAO_qmax
import Definitions.hex_66.hex_0b.Def_DelayedGamesMAO_dtot

set_option autoImplicit false

open DelayedGamesMAO

theorem solution (T : ℕ) (hT : 1 ≤ T) (d : ℕ → ℕ) (hd : ∀ t ∈ Finset.Icc 1 T, t + d t ≤ T) :
    (∀ t ∈ Finset.Icc 1 T,
      (Disjoint (observed d t) (pending d t) ∧
        observed d t ∪ pending d t = Finset.Icc 1 (t - 1)) ∧
      (Disjoint (observed d t) (newObs d t) ∧
        observed d (t + 1) = observed d t ∪ newObs d t) ∧
      (Disjoint (pending d (t + 1)) (newObs d t) ∧
        active d t = pending d (t + 1) ∪ newObs d t)) ∧
    ((∀ t ∈ Finset.Icc 1 T, ∀ t' ∈ Finset.Icc 1 T, t ≠ t' →
        Disjoint (newObs d t) (newObs d t')) ∧
      (Finset.Icc 1 T).biUnion (newObs d) = Finset.Icc 1 T) ∧
    ((∀ t ∈ Finset.Icc 1 T,
        (q d (t + 1) : ℤ) = q d t + 1 - (newObs d t).card ∧ q d (t + 1) ≤ q d t + 1) ∧
      q d 1 = 1 ∧ pending d 1 = ∅ ∧ pending d (T + 1) = ∅) ∧
    ∑ t ∈ Finset.Icc 1 T, sigma d t = dtot d T ∧
    qmax d T ^ 2 ≤ T + 2 * dtot d T := by
  have hpend_q : ∀ t, q d t = (pending d t).card + 1 := by
    intro t
    unfold q active
    rw [Finset.card_insert_of_notMem (by
      simp only [pending, Finset.mem_filter, Finset.mem_Icc]; omega)]
  have hDA : ∀ t, 1 ≤ t → Disjoint (pending d (t + 1)) (newObs d t) ∧
      active d t = pending d (t + 1) ∪ newObs d t := by
    intro t ht
    constructor
    · rw [Finset.disjoint_left]
      intro s h1 h2
      simp only [pending, newObs, Finset.mem_filter, Finset.mem_Icc] at h1 h2
      omega
    · ext s
      simp only [active, pending, newObs, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc,
        Finset.mem_insert]
      omega
  have hp1 : pending d 1 = ∅ := by
    unfold pending
    apply Finset.filter_false_of_mem
    intro r hr
    rw [Finset.mem_Icc] at hr
    omega
  have hcard : ∀ A : Finset ℕ, A.card * A.card ≤ 2 * ∑ a ∈ A, a + A.card := by
    intro A
    induction A using Finset.induction_on_max with
    | empty => simp
    | insert a s hlt ih =>
      have hna : a ∉ s := fun h => lt_irrefl _ (hlt a h)
      rw [Finset.card_insert_of_notMem hna, Finset.sum_insert hna]
      have hc : s.card ≤ a := by
        have hsub : s ⊆ Finset.range a := fun x hx => Finset.mem_range.mpr (hlt x hx)
        simpa using Finset.card_le_card hsub
      nlinarith
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_, hp1, ?_⟩, ?_, ?_⟩
  · intro t ht
    rw [Finset.mem_Icc] at ht
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, hDA t ht.1⟩
    · rw [Finset.disjoint_left]
      intro s h1 h2
      simp only [observed, pending, Finset.mem_filter, Finset.mem_Icc] at h1 h2
      omega
    · ext s
      simp only [observed, pending, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      omega
    · rw [Finset.disjoint_left]
      intro s h1 h2
      simp only [observed, newObs, Finset.mem_filter, Finset.mem_Icc] at h1 h2
      omega
    · ext s
      simp only [observed, newObs, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      omega
  · intro t _ t' _ hne
    rw [Finset.disjoint_left]
    intro s h1 h2
    simp only [newObs, Finset.mem_filter, Finset.mem_Icc] at h1 h2
    omega
  · ext s
    simp only [Finset.mem_biUnion, newObs, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨t, ht, hs⟩
      omega
    · intro hs
      have := hd s (Finset.mem_Icc.mpr hs)
      exact ⟨s + d s, by omega, by omega⟩
  · intro t ht
    rw [Finset.mem_Icc] at ht
    obtain ⟨hD, hA⟩ := hDA t ht.1
    have h1 : q d t = (pending d (t + 1)).card + (newObs d t).card := by
      unfold q
      rw [hA, Finset.card_union_of_disjoint hD]
    have h2 := hpend_q (t + 1)
    constructor
    · rw [h1, h2]; push_cast; ring
    · omega
  · rw [hpend_q 1, hp1]; simp
  · unfold pending
    rw [Nat.add_sub_cancel]
    apply Finset.filter_false_of_mem
    intro r hr
    have := hd r hr
    omega
  · unfold dtot
    have e : ∀ t ∈ Finset.Icc 1 T, sigma d t =
        ∑ s ∈ Finset.Icc 1 T, if (s < t ∧ t ≤ s + d s) then 1 else 0 := by
      intro t ht
      rw [← Finset.card_filter]
      show (pending d t).card = _
      congr 1
      ext s
      simp only [pending, Finset.mem_filter, Finset.mem_Icc]
      rw [Finset.mem_Icc] at ht
      omega
    rw [Finset.sum_congr rfl e, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s hs
    rw [← Finset.card_filter]
    have hds := hd s hs
    have hF : (Finset.Icc 1 T).filter (fun t => s < t ∧ t ≤ s + d s) = Finset.Ioc s (s + d s) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      rw [Finset.mem_Icc] at hs
      omega
    rw [hF, Nat.card_Ioc]
    omega
  · obtain ⟨ts, hts, hsup⟩ :=
      Finset.exists_mem_eq_sup (Finset.Icc 1 T) (Finset.nonempty_Icc.mpr hT) (q d)
    unfold qmax
    rw [hsup, hpend_q ts]
    rw [Finset.mem_Icc] at hts
    obtain ⟨P, hP⟩ : ∃ P, P = pending d ts := ⟨_, rfl⟩
    rw [← hP]
    have hPm : ∀ s ∈ P, 1 ≤ s ∧ s < ts ∧ ts ≤ s + d s := by
      intro s hs
      rw [hP] at hs
      simp only [pending, Finset.mem_filter, Finset.mem_Icc] at hs
      omega
    have hinj : ∀ x ∈ P, ∀ y ∈ P, ts - x - 1 = ts - y - 1 → x = y := by
      intro x hx y hy h
      have := hPm x hx
      have := hPm y hy
      omega
    have h1 := hcard (P.image (fun s => ts - s - 1))
    rw [Finset.card_image_of_injOn (fun x hx y hy h =>
      hinj x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) h), Finset.sum_image hinj] at h1
    have h2 : ∑ s ∈ P, (ts - s - 1 + 1) ≤ ∑ s ∈ P, d s := Finset.sum_le_sum fun s hs => by
      have := hPm s hs
      omega
    rw [Finset.sum_add_distrib] at h2
    have hone : ∑ s ∈ P, 1 = P.card := by simp
    rw [hone] at h2
    have h3 : ∑ s ∈ P, d s ≤ dtot d T := by
      unfold dtot
      apply Finset.sum_le_sum_of_subset
      intro s hs
      have := hPm s hs
      rw [Finset.mem_Icc]
      omega
    have h4 : P.card + 1 ≤ T := by
      have hsub : P ⊆ Finset.Icc 1 (ts - 1) := by
        intro s hs
        have := hPm s hs
        rw [Finset.mem_Icc]
        omega
      have := Finset.card_le_card hsub
      rw [Nat.card_Icc] at this
      omega
    have h5 : (P.card + 1) ^ 2 = P.card * P.card + 2 * P.card + 1 := by ring
    rw [h5]
    linarith
