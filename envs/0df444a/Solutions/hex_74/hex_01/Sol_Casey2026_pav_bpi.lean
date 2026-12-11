-- Prove2me | solution 1 for Casey2026.pav_bpi
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T02:54:06.020945+00:00
-- url     : https://prove2.me/submissions/2d40d863-39fb-4b9a-8545-d19c2ee959c6

import Definitions.hex_5b.hex_7d.Def_Casey2026_Defs
import Mathlib

open Casey2026

namespace Casey2026.PavBpi

variable {V C : Type*} [DecidableEq C]

/-- Satisfaction after swapping `w ∈ W` for `c ∉ W`. -/
theorem sat_swap (E : Election V C) (W : Finset C) (c w : C) (hc : c ∉ W) (i : V) :
    sat E (insert c (W.erase w)) i + (if w ∈ E.approves i ∩ W then 1 else 0)
      = sat E W i + (if c ∈ E.approves i then 1 else 0) := by
  unfold sat
  have hcW : c ∉ E.approves i ∩ W.erase w := fun h =>
    hc (Finset.mem_of_mem_erase (Finset.mem_inter.1 h).2)
  have h1 : (E.approves i ∩ insert c (W.erase w)).card
      = (E.approves i ∩ W.erase w).card + (if c ∈ E.approves i then 1 else 0) := by
    by_cases h : c ∈ E.approves i
    · rw [Finset.inter_insert_of_mem h, Finset.card_insert_of_notMem hcW, if_pos h]
    · rw [Finset.inter_insert_of_notMem h, if_neg h, add_zero]
  have h2 : (E.approves i ∩ W.erase w).card + (if w ∈ E.approves i ∩ W then 1 else 0)
      = (E.approves i ∩ W).card := by
    rw [Finset.inter_erase]
    by_cases h : w ∈ E.approves i ∩ W
    · rw [if_pos h, Finset.card_erase_of_mem h]
      have := Finset.card_pos.2 ⟨w, h⟩
      omega
    · rw [if_neg h, Finset.erase_eq_of_notMem h, add_zero]
  omega

/-- The change of one voter's harmonic score under the swap. -/
theorem harmonic_swap (s s' : ℕ) (a b : Prop) [Decidable a] [Decidable b]
    (h : s' + (if b then 1 else 0) = s + (if a then 1 else 0)) :
    harmonic s' - harmonic s
      = (if a ∧ ¬ b then 1 / ((s : ℚ) + 1) else 0) - (if ¬ a ∧ b then 1 / (s : ℚ) else 0) := by
  by_cases ha : a <;> by_cases hb : b <;> simp only [ha, hb, if_true, if_false] at h
  · have : s' = s := by omega
    subst this
    simp [ha, hb]
  · have : s' = s + 1 := by omega
    subst this
    rw [harmonic_succ]
    simp [ha, hb]
  · have : s = s' + 1 := by omega
    subst this
    rw [harmonic_succ]
    simp [ha, hb]
  · have : s' = s := by omega
    subst this
    simp [ha, hb]

end Casey2026.PavBpi

open Casey2026.PavBpi

theorem solution {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C] [Nonempty V] (E : Election V C) {W : Finset C} (hk : 1 ≤ E.k)
    (hW : W.card = E.k) (hopt : ∀ W' : Finset C, W'.card = E.k → PAV E W' ≤ PAV E W) :
    BPI E W := by
  classical
  intro c hc
  -- the per-voter, per-swap gain
  set g : V → C → ℚ := fun i w =>
    (if c ∈ E.approves i ∧ ¬ w ∈ E.approves i ∩ W then 1 / ((sat E W i : ℚ) + 1) else 0)
      - (if ¬ c ∈ E.approves i ∧ w ∈ E.approves i ∩ W then 1 / (sat E W i : ℚ) else 0) with hg
  -- each swap does not increase the PAV score
  have hswap : ∀ w ∈ W, ∑ i, g i w ≤ 0 := by
    intro w hw
    have hcard : (insert c (W.erase w)).card = E.k := by
      rw [Finset.card_insert_of_notMem (fun h => hc (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem hw, ← hW]
      have := Finset.card_pos.2 ⟨w, hw⟩
      omega
    have h := hopt _ hcard
    unfold PAV at h
    have e : ∑ i, g i w = ∑ i, harmonic (sat E (insert c (W.erase w)) i)
        - ∑ i, harmonic (sat E W i) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [harmonic_swap (sat E W i) (sat E (insert c (W.erase w)) i) (c ∈ E.approves i)
        (w ∈ E.approves i ∩ W) (sat_swap E W c w hc i)]
    rw [e]
    linarith
  -- sum over all swaps and exchange the order of summation
  have hsum : ∑ i, ∑ w ∈ W, g i w ≤ 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_nonpos hswap
  -- lower bound for each voter
  have hfilter : ∀ i, (W.filter (fun w => w ∈ E.approves i ∩ W)).card = sat E W i := by
    intro i
    unfold sat
    congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_inter]
    tauto
  have hlow : ∀ i, (if c ∈ E.approves i then ((E.k : ℚ) + 1) / ((sat E W i : ℚ) + 1) else 0) - 1
      ≤ ∑ w ∈ W, g i w := by
    intro i
    have hs : (sat E W i : ℚ) + 1 ≠ 0 := by positivity
    by_cases h : c ∈ E.approves i
    · have e : ∑ w ∈ W, g i w
          = ((W.filter (fun w => ¬ w ∈ E.approves i ∩ W)).card : ℚ) * (1 / ((sat E W i : ℚ) + 1)) := by
        simp only [hg, h, true_and, not_true_eq_false, false_and, if_false, sub_zero]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hc2 := Finset.card_filter_add_card_filter_not (s := W) (fun w => w ∈ E.approves i ∩ W)
      rw [hfilter i, hW] at hc2
      have hc3 : ((W.filter (fun w => ¬ w ∈ E.approves i ∩ W)).card : ℚ)
          = (E.k : ℚ) - (sat E W i : ℚ) := by
        have : ((sat E W i + (W.filter (fun w => ¬ w ∈ E.approves i ∩ W)).card : ℕ) : ℚ)
            = (E.k : ℚ) := by rw [hc2]
        push_cast at this
        linarith
      rw [e, hc3, if_pos h]
      apply le_of_eq
      field_simp
      ring
    · have e : ∑ w ∈ W, g i w
          = -(((W.filter (fun w => w ∈ E.approves i ∩ W)).card : ℚ) * (1 / (sat E W i : ℚ))) := by
        simp only [hg, h, false_and, if_false, not_false_eq_true, true_and, zero_sub]
        rw [Finset.sum_neg_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [e, hfilter i, if_neg h, zero_sub, neg_le_neg_iff]
      by_cases h0 : sat E W i = 0
      · simp [h0]
      · have : (sat E W i : ℚ) ≠ 0 := by exact_mod_cast h0
        rw [mul_one_div_cancel this]
  -- assemble
  have htotal : ((E.k : ℚ) + 1) * ∑ i ∈ approversIn E Finset.univ c, (1 : ℚ) / (sat E W i + 1)
      - (Fintype.card V : ℚ) ≤ 0 := by
    have e : ∑ i, ((if c ∈ E.approves i then ((E.k : ℚ) + 1) / ((sat E W i : ℚ) + 1) else 0) - 1)
        = ((E.k : ℚ) + 1) * ∑ i ∈ approversIn E Finset.univ c, (1 : ℚ) / (sat E W i + 1)
          - (Fintype.card V : ℚ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      congr 1
      unfold approversIn
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : c ∈ E.approves i
      · rw [if_pos h, if_pos h]; ring
      · rw [if_neg h, if_neg h, mul_zero]
    rw [← e]
    exact le_trans (Finset.sum_le_sum fun i _ => hlow i) hsum
  -- conclude `B ≤ n / (k + 1) < n / k`
  have hn : (0 : ℚ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hk' : (1 : ℚ) ≤ E.k := by exact_mod_cast hk
  have hB : 0 ≤ ∑ i ∈ approversIn E Finset.univ c, (1 : ℚ) / (sat E W i + 1) :=
    Finset.sum_nonneg fun i _ => by positivity
  unfold quota
  rw [lt_div_iff₀ (by linarith)]
  rcases eq_or_lt_of_le hB with h0 | h0
  · rw [← h0, zero_mul]
    exact hn
  · nlinarith
