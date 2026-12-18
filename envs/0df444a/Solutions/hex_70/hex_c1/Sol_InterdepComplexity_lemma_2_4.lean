-- Prove2me | solution 1 for InterdepComplexity.lemma_2_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:54:17.709399+00:00
-- url     : https://prove2.me/submissions/c4a3e87a-70e9-450d-972c-2b8729db2174

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_cf.hex_88.Def_InterdepComplexity_Ratios

open InterdepComplexity

namespace InterdepComplexity.L24

theorem key {n : ℕ} (x ρ : Fin n → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1)
    (hρ : ∀ i, 0 < ρ i) : 1 / (∑ i, x i * ρ i) ≤ ∑ i, x i / ρ i := by
  have hex : ∃ i ∈ Finset.univ, 0 < x i * ρ i := by
    by_contra h
    push Not at h
    have : ∀ i, x i = 0 := fun i => by
      have h1 := h i (Finset.mem_univ _)
      have h2 := hx0 i
      have h3 := hρ i
      by_contra hne
      have : 0 < x i := lt_of_le_of_ne h2 (Ne.symm hne)
      have := mul_pos this h3
      linarith
    simp [this] at hs
  have ha : 0 < ∑ i, x i * ρ i :=
    Finset.sum_pos' (fun i _ => mul_nonneg (hx0 i) (hρ i).le) hex
  set a := ∑ i, x i * ρ i with ha_def
  have tang : ∀ i, x i * (2 / a - ρ i / a ^ 2) ≤ x i / ρ i := by
    intro i
    have h1 : 2 / a - ρ i / a ^ 2 ≤ 1 / ρ i := by
      rw [show 2 / a - ρ i / a ^ 2 = (2 * a - ρ i) / a ^ 2 by field_simp]
      rw [div_le_div_iff₀ (by positivity) (hρ i)]
      nlinarith [sq_nonneg (a - ρ i)]
    calc x i * (2 / a - ρ i / a ^ 2) ≤ x i * (1 / ρ i) :=
          mul_le_mul_of_nonneg_left h1 (hx0 i)
      _ = x i / ρ i := by ring
  have hsum : ∑ i, x i * (2 / a - ρ i / a ^ 2) = 1 / a := by
    have : ∑ i, x i * (2 / a - ρ i / a ^ 2) = 2 / a * ∑ i, x i - a / a ^ 2 := by
      rw [ha_def, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
      congr 1; ext i; ring
    rw [this, hs]; field_simp; ring
  rw [← hsum]
  exact Finset.sum_le_sum fun i _ => tang i

theorem det_eq {n : ℕ} (x ρ : Fin n → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1)
    (hd : ∀ i, x i = 0 ∨ x i = 1) : 1 / (∑ i, x i * ρ i) = ∑ i, x i / ρ i := by
  obtain ⟨i, hi⟩ : ∃ i, x i = 1 := by
    by_contra h
    push Not at h
    have : ∀ i, x i = 0 := fun i => (hd i).resolve_right (h i)
    simp [this] at hs
  have hoth : ∀ j, j ≠ i → x j = 0 := by
    intro j hj
    rcases hd j with h | h
    · exact h
    · exfalso
      have : x i + x j ≤ ∑ l, x l := by
        have := Finset.sum_le_sum_of_subset_of_nonneg (f := x)
          (Finset.subset_univ ({i, j} : Finset (Fin n))) (fun l _ _ => hx0 l)
        rwa [Finset.sum_pair (Ne.symm hj)] at this
      linarith
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [hoth j hj]; ring) (by simp),
    Finset.sum_eq_single i (fun j _ hj => by rw [hoth j hj]; ring) (by simp), hi]
  ring

theorem main {n k : ℕ} (ρ : Fin n → Profile n k → ℝ) (hρ : ∀ i s, 0 < ρ i s)
    (x : AllocRule n k) (hx : IsAllocRule x) :
    ratioV ρ x ≤ ratioC ρ x ∧ (IsDeterministic x → ratioV ρ x = ratioC ρ x) := by
  constructor
  · unfold ratioV ratioC
    rcases isEmpty_or_nonempty (Profile n k) with h | h
    · simp [Real.iSup_of_isEmpty]
    · exact ciSup_le fun s => le_trans
        (key (fun i => x i s) (fun i => ρ i s) (fun i => (hx.1 i s).1) (hx.2 s) (fun i => hρ i s))
        (le_ciSup (f := fun s => ∑ i, x i s / ρ i s) (Finite.bddAbove_range _) s)
  · intro hd
    unfold ratioV ratioC
    congr 1
    funext s
    exact det_eq (fun i => x i s) (fun i => ρ i s) (fun i => (hx.1 i s).1) (hx.2 s)
      (fun i => hd i s)

end InterdepComplexity.L24

theorem solution {n k : ℕ} (ρ : Fin n → InterdepComplexity.Profile n k → ℝ) (hρ : ∀ i s, 0 < ρ i s)
    (x : InterdepComplexity.AllocRule n k) (hx : InterdepComplexity.IsAllocRule x) :
    InterdepComplexity.ratioV ρ x ≤ InterdepComplexity.ratioC ρ x ∧
      (InterdepComplexity.IsDeterministic x →
        InterdepComplexity.ratioV ρ x = InterdepComplexity.ratioC ρ x) :=
  InterdepComplexity.L24.main ρ hρ x hx
