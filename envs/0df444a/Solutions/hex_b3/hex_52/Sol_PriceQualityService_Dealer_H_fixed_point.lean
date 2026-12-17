-- Prove2me | solution 1 for PriceQualityService.Dealer.H_fixed_point
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-08T09:08:35.595801+00:00
-- url     : https://prove2.me/submissions/705c9249-1aaf-4d4f-a2f6-a7657a514814

import Mathlib
import Definitions.hex_c7.hex_44.Def_PriceQualityService_Dealer_Model
import Definitions.hex_9a.hex_92.Def_PriceQualityService_Dealer_Breakpoints
import Theorems.hex_c9.hex_51.Thm_PriceQualityService_Dealer_eq_EC_11

open Finset

namespace PriceQualityService.Dealer.HFixAux

variable {N : ℕ} (α a b c s p q : Fin N → ℝ) (ts tl : ℝ)

lemma attraction_pos (t : ℝ) (i : Fin N) : 0 < attraction α s p q t i := Real.exp_pos _

lemma hLong_anti (i : Fin N) : Antitone (hLong α a b c s p q tl i) := by
  intro x y hxy
  unfold hLong
  have := attraction_pos α s p q tl i
  nlinarith

lemma hShort_anti (i : Fin N) : Antitone (hShort α a b c s p q ts i) := by
  intro x y hxy
  unfold hShort
  have := attraction_pos α s p q ts i
  nlinarith

lemma hMax_anti (i : Fin N) : Antitone (hMax α a b c s p q ts tl i) := by
  intro x y hxy
  unfold hMax
  have h1 := hLong_anti α a b c s p q tl i hxy
  have h2 := hShort_anti α a b c s p q ts i hxy
  exact max_le_max (max_le_max h1 h2) le_rfl

lemma bigH_anti : Antitone (bigH α a b c s p q ts tl) := by
  intro x y hxy
  unfold bigH
  exact Finset.sum_le_sum fun i _ => hMax_anti α a b c s p q ts tl i hxy

lemma hMax_nonneg (i : Fin N) (r : ℝ) : 0 ≤ hMax α a b c s p q ts tl i r := le_max_right _ _

lemma bigH_nonneg (r : ℝ) : 0 ≤ bigH α a b c s p q ts tl r :=
  Finset.sum_nonneg fun i _ => hMax_nonneg α a b c s p q ts tl i r

lemma bigH_cont : Continuous (bigH α a b c s p q ts tl) := by
  unfold bigH hMax hLong hShort
  fun_prop

/-- The pair sum is bounded by `H`. -/
lemma pair_le (r : ℝ) (Sl Ss : Finset (Fin N)) (hd : Disjoint Sl Ss) :
    ∑ i ∈ Sl, hLong α a b c s p q tl i r + ∑ i ∈ Ss, hShort α a b c s p q ts i r ≤
      bigH α a b c s p q ts tl r := by
  have h1 : ∑ i ∈ Sl, hLong α a b c s p q tl i r ≤ ∑ i ∈ Sl, hMax α a b c s p q ts tl i r :=
    Finset.sum_le_sum fun i _ => le_trans (le_max_left _ _) (le_max_left _ _)
  have h2 : ∑ i ∈ Ss, hShort α a b c s p q ts i r ≤ ∑ i ∈ Ss, hMax α a b c s p q ts tl i r :=
    Finset.sum_le_sum fun i _ => le_trans (le_max_right _ _) (le_max_left _ _)
  have h3 : ∑ i ∈ Sl, hMax α a b c s p q ts tl i r + ∑ i ∈ Ss, hMax α a b c s p q ts tl i r =
      ∑ i ∈ Sl ∪ Ss, hMax α a b c s p q ts tl i r := (Finset.sum_union hd).symm
  have h4 : ∑ i ∈ Sl ∪ Ss, hMax α a b c s p q ts tl i r ≤ bigH α a b c s p q ts tl r := by
    unfold bigH
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun i _ _ => hMax_nonneg α a b c s p q ts tl i r
  linarith

/-- The maximizing pair. -/
lemma pair_attain (r : ℝ) : ∃ Sl Ss : Finset (Fin N), Disjoint Sl Ss ∧
    bigH α a b c s p q ts tl r =
      ∑ i ∈ Sl, hLong α a b c s p q tl i r + ∑ i ∈ Ss, hShort α a b c s p q ts i r := by
  classical
  set L := fun i => hLong α a b c s p q tl i r
  set S := fun i => hShort α a b c s p q ts i r
  let Sl : Finset (Fin N) := univ.filter fun i => S i ≤ L i ∧ 0 ≤ L i
  let Ss : Finset (Fin N) := univ.filter fun i => ¬ (S i ≤ L i ∧ 0 ≤ L i) ∧ 0 ≤ S i
  refine ⟨Sl, Ss, ?_, ?_⟩
  · rw [Finset.disjoint_filter]
    intro i _ h1 h2
    exact h2.1 h1
  · have hpt : ∀ i, hMax α a b c s p q ts tl i r =
        (if i ∈ Sl then L i else 0) + (if i ∈ Ss then S i else 0) := by
      intro i
      simp only [hMax, Sl, Ss, Finset.mem_filter, Finset.mem_univ, true_and]
      change max (max (L i) (S i)) 0 = _
      by_cases h1 : S i ≤ L i ∧ 0 ≤ L i
      · rw [if_pos h1, if_neg (fun h => h.1 h1)]
        rw [max_eq_left h1.1, max_eq_left h1.2]; ring
      · rw [if_neg h1]
        have hL : L i < S i ∨ L i < 0 := by
          by_contra hc; push_neg at hc; exact h1 ⟨hc.1, hc.2⟩
        by_cases h2 : 0 ≤ S i
        · rw [if_pos ⟨h1, h2⟩]
          rcases hL with h | h
          · rw [max_eq_right h.le, max_eq_left h2]; ring
          · rw [max_eq_right (show L i ≤ S i by linarith), max_eq_left h2]; ring
        · rw [if_neg (fun h => h2 h.2)]
          push_neg at h2
          rw [max_eq_right (max_le (by rcases hL with h | h <;> linarith) h2.le)]; ring
    unfold bigH
    rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_add_distrib,
      Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.univ_inter, Finset.univ_inter]

end PriceQualityService.Dealer.HFixAux

open PriceQualityService.Dealer PriceQualityService.Dealer.HFixAux in
theorem solution {N : ℕ} (α a b c s p q : Fin N → ℝ) (ts tl : ℝ) :
    (∀ r : ℝ, IsGreatest
        {v : ℝ | ∃ Sl Ss : Finset (Fin N), Disjoint Sl Ss ∧
          v = ∑ i ∈ Sl, hLong α a b c s p q tl i r + ∑ i ∈ Ss, hShort α a b c s p q ts i r}
        (bigH α a b c s p q ts tl r)) ∧
    Antitone (bigH α a b c s p q ts tl) ∧
    (∃! r : ℝ, r = bigH α a b c s p q ts tl r) ∧
    (∀ r : ℝ, r = bigH α a b c s p q ts tl r →
      IsGreatest
        {v : ℝ | ∃ Sl Ss : Finset (Fin N), Disjoint Sl Ss ∧
          v = dealerProfit α a b c s p q ts tl Sl Ss} r) := by
  have hanti := bigH_anti α a b c s p q ts tl
  refine ⟨?_, hanti, ?_, ?_⟩
  · intro r
    refine ⟨?_, ?_⟩
    · obtain ⟨Sl, Ss, hd, he⟩ := pair_attain α a b c s p q ts tl r
      exact ⟨Sl, Ss, hd, he⟩
    · rintro v ⟨Sl, Ss, hd, rfl⟩
      exact pair_le α a b c s p q ts tl r Sl Ss hd
  · -- existence by IVT, uniqueness by strict monotonicity of r - H r
    set H := bigH α a b c s p q ts tl
    have hc : Continuous fun r => r - H r := continuous_id.sub (bigH_cont α a b c s p q ts tl)
    have h0 : 0 ≤ H 0 := bigH_nonneg α a b c s p q ts tl 0
    have hIVT : (0 : ℝ) ∈ Set.Icc ((fun r => r - H r) 0) ((fun r => r - H r) (H 0)) := by
      constructor
      · simp only; linarith
      · simp only; linarith [hanti h0]
    obtain ⟨r, _, hr⟩ := intermediate_value_Icc h0 hc.continuousOn hIVT
    refine ⟨r, by simp only at hr; linarith, ?_⟩
    intro y hy
    rcases lt_trichotomy y r with h | h | h
    · have := hanti h.le; simp only at hr; linarith
    · exact h
    · have := hanti h.le; simp only at hr; linarith
  · intro r hr
    refine ⟨?_, ?_⟩
    · obtain ⟨Sl, Ss, hd, he⟩ := pair_attain α a b c s p q ts tl r
      refine ⟨Sl, Ss, hd, ?_⟩
      exact (PriceQualityService.Dealer.eq_EC_11 α a b c s p q ts tl Sl Ss hd r).2 (hr.trans he)
    · rintro v ⟨Sl, Ss, hd, rfl⟩
      set v := dealerProfit α a b c s p q ts tl Sl Ss
      have hv := (PriceQualityService.Dealer.eq_EC_11 α a b c s p q ts tl Sl Ss hd v).1 rfl
      by_contra hlt
      push_neg at hlt
      have h1 := pair_le α a b c s p q ts tl v Sl Ss hd
      have h2 := hanti hlt.le
      linarith
