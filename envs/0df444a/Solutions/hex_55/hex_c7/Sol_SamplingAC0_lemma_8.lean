-- Prove2me | solution 1 for SamplingAC0.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T20:17:34.406291+00:00
-- url     : https://prove2.me/submissions/1c4fc87f-db86-418a-bd5d-85a1fb425a0a

import Mathlib
import Definitions.hex_0f.hex_37.Def_SamplingAC0_law
import Definitions.hex_a5.hex_7f.Def_SamplingAC0_tvDist
import Definitions.hex_b9.hex_bc.Def_SamplingAC0_minEntropy

set_option autoImplicit false

namespace SamplingAC0.L8Lib

variable {β : Type} [Fintype β]

lemma sum_toReal (P : PMF β) : ∑ x, (P x).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top P a)]
  have : ∑ a, P a = 1 := by rw [← PMF.tsum_coe P, tsum_fintype]
  rw [this]; simp

lemma pr_eq (P : PMF β) (E : Set β) [DecidablePred (· ∈ E)] :
    pr P E = ∑ x, if x ∈ E then (P x).toReal else 0 := by
  unfold pr
  apply Finset.sum_congr rfl; intro x _
  by_cases h : x ∈ E <;> simp [h]

lemma condOn_apply (P : PMF β) (E : Set β) [DecidablePred (· ∈ E)] (hpos : 0 < pr P E) (x : β) :
    ((condOn P E) x).toReal = (if x ∈ E then (P x).toReal else 0) / pr P E := by
  have h : ∃ a ∈ E, a ∈ P.support := by
    by_contra hc
    push Not at hc
    have : pr P E = 0 := by
      rw [pr_eq]
      apply Finset.sum_eq_zero; intro a _
      by_cases ha : a ∈ E
      · have := hc a ha
        rw [PMF.mem_support_iff, not_not] at this
        simp [ha, this]
      · simp [ha]
    linarith
  unfold condOn
  rw [dif_pos h, PMF.filter_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, tsum_fintype,
    ENNReal.toReal_sum (fun a _ => by
      by_cases ha : a ∈ E <;> simp [Set.indicator_apply, ha, PMF.apply_ne_top])]
  rw [div_eq_mul_inv, pr_eq]
  congr 1
  · by_cases hx : x ∈ E <;> simp [Set.indicator_apply, hx]
  · congr 1
    apply Finset.sum_congr rfl; intro a _
    by_cases ha : a ∈ E <;> simp [Set.indicator_apply, ha]

lemma iSup_pos (P : PMF β) : 0 < ⨆ x, (P x).toReal := by
  have hne : Nonempty β := by
    obtain ⟨a, _⟩ := P.support_nonempty
    exact ⟨a⟩
  by_contra h
  push Not at h
  have hb : BddAbove (Set.range fun x => (P x).toReal) := Set.finite_range _ |>.bddAbove
  have : ∀ x, (P x).toReal ≤ 0 := fun x => (le_ciSup hb x).trans h
  have hs := sum_toReal P
  have : ∑ x, (P x).toReal ≤ 0 := Finset.sum_nonpos (fun x _ => this x)
  linarith

theorem main : ∃ c : ℝ, 0 < c ∧ ∀ (β : Type) [Fintype β] (P S : PMF β) (ε : ℝ), 0 < ε →
    ε ≤ 1 / 2 → tvDist P S ≤ 1 - ε →
    ∃ S₀ : Set β, S₀ ⊆ S.support ∧ pr P S₀ ≥ ε / 2 ∧
      (∀ x, ((condOn P S₀) x).toReal ≤ 4 * (S x).toReal / ε ^ 2) ∧
      minEntropy (condOn P S₀) ≥ minEntropy S - c * Real.logb 2 (1 / ε) := by
  classical
  refine ⟨4, by norm_num, ?_⟩
  intro β _ P S ε hε hε2 htv
  set p : β → ℝ := fun x => (P x).toReal with hp
  set s : β → ℝ := fun x => (S x).toReal with hs
  have hp0 : ∀ x, 0 ≤ p x := fun x => ENNReal.toReal_nonneg
  have hs0 : ∀ x, 0 ≤ s x := fun x => ENNReal.toReal_nonneg
  let S₀ : Set β := {x | S x ≠ 0 ∧ p x * ε ≤ 2 * s x}
  have hsub : S₀ ⊆ S.support := fun x hx => (PMF.mem_support_iff S x).mpr hx.1
  -- Σ min ≥ ε
  have hmin : ε ≤ ∑ x, min (p x) (s x) := by
    have e : ∀ x, min (p x) (s x) = (p x + s x - |p x - s x|) / 2 := by
      intro x
      rcases le_total (p x) (s x) with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
    simp only [e]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ x, p x = 1 := sum_toReal P
    have h2 : ∑ x, s x = 1 := sum_toReal S
    rw [h1, h2]
    unfold tvDist at htv
    linarith
  have hpr : ε / 2 ≤ pr P S₀ := by
    rw [pr_eq]
    have hb : ∀ x, min (p x) (s x) ≤ (if x ∈ S₀ then p x else 0) + ε / 2 * p x := by
      intro x
      by_cases hx : x ∈ S₀
      · rw [if_pos hx]; have := min_le_left (p x) (s x); nlinarith [hp0 x]
      · rw [if_neg hx]
        simp only [S₀, Set.mem_setOf_eq, not_and_or, not_not, not_le] at hx
        rcases hx with h | h
        · have : s x = 0 := by simp [hs, h]
          rw [this, min_eq_right (hp0 x)]; nlinarith [hp0 x]
        · have := min_le_right (p x) (s x); nlinarith
    have := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hb x)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_toReal P] at this
    linarith
  have hprpos : 0 < pr P S₀ := by linarith
  have hcond : ∀ x, ((condOn P S₀) x).toReal ≤ 4 * (S x).toReal / ε ^ 2 := by
    intro x
    rw [condOn_apply P S₀ hprpos x]
    by_cases hx : x ∈ S₀
    · rw [if_pos hx, div_le_div_iff₀ hprpos (by positivity)]
      have h2 := hx.2
      change (P x).toReal * ε ≤ 2 * (S x).toReal at h2
      have hpx : 0 ≤ (P x).toReal := ENNReal.toReal_nonneg
      calc (P x).toReal * ε ^ 2 = ((P x).toReal * ε) * ε := by ring
        _ ≤ (2 * (S x).toReal) * ε := mul_le_mul_of_nonneg_right h2 hε.le
        _ = 4 * (S x).toReal * (ε / 2) := by ring
        _ ≤ 4 * (S x).toReal * pr P S₀ :=
            mul_le_mul_of_nonneg_left hpr (by positivity)
    · rw [if_neg hx, zero_div]; positivity
  refine ⟨S₀, hsub, hpr, hcond, ?_⟩
  -- min-entropy
  have hbS : BddAbove (Set.range fun x => (S x).toReal) := Set.finite_range _ |>.bddAbove
  have hsup : (⨆ x, ((condOn P S₀) x).toReal) ≤ 4 / ε ^ 2 * ⨆ x, (S x).toReal := by
    have hne : Nonempty β := by
      obtain ⟨a, _⟩ := P.support_nonempty
      exact ⟨a⟩
    apply ciSup_le
    intro x
    refine (hcond x).trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
    exact mul_le_mul_of_nonneg_left (le_ciSup hbS x) (by norm_num)
  have hc0 := iSup_pos (condOn P S₀)
  have hS0 := iSup_pos S
  unfold minEntropy
  have hl := Real.logb_le_logb_of_le (b := 2) (by norm_num) hc0 hsup
  rw [Real.logb_mul (by positivity) hS0.ne'] at hl
  have hlog : Real.logb 2 (4 / ε ^ 2) ≤ 4 * Real.logb 2 (1 / ε) := by
    have h1 : 1 ≤ Real.logb 2 (1 / ε) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
      rw [Real.rpow_one, le_div_iff₀ hε]; linarith
    have : (4 : ℝ) / ε ^ 2 = 2 ^ 2 * (1 / ε) ^ 2 := by field_simp; norm_num
    rw [this, Real.logb_mul (by norm_num) (by positivity), Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    push_cast
    linarith
  linarith

end SamplingAC0.L8Lib

open SamplingAC0 in
theorem solution : ∃ c : ℝ, 0 < c ∧ ∀ (β : Type) [Fintype β] (P S : PMF β) (ε : ℝ), 0 < ε →
    ε ≤ 1 / 2 → tvDist P S ≤ 1 - ε →
    ∃ S₀ : Set β, S₀ ⊆ S.support ∧ pr P S₀ ≥ ε / 2 ∧
      (∀ x, ((condOn P S₀) x).toReal ≤ 4 * (S x).toReal / ε ^ 2) ∧
      minEntropy (condOn P S₀) ≥ minEntropy S - c * Real.logb 2 (1 / ε) :=
  SamplingAC0.L8Lib.main
