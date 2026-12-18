-- Prove2me | solution 1 for InterdepComplexity.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T00:29:54.733485+00:00
-- url     : https://prove2.me/submissions/fcb530a7-fdd0-44bd-9e78-e6aa14c20e6c

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_cf.hex_88.Def_InterdepComplexity_Ratios
import Definitions.hex_d7.hex_38.Def_InterdepComplexity_Reformulations

set_option autoImplicit false

namespace InterdepComplexity.L43

variable {n k : ℕ}

/-- for a deterministic rule with a unique selected agent `i0`, `∑ x ρ = ρ_{i0}` -/
theorem sum_single (x : AllocRule n k) (ρ : Fin n → Profile n k → ℝ) (s : Profile n k) (i0 : Fin n)
    (h1 : x i0 s = 1) (h0 : ∀ j, j ≠ i0 → x j s = 0) : ∑ i, x i s * ρ i s = ρ i0 s := by
  rw [Finset.sum_eq_single i0 (fun j _ hj => by rw [h0 j hj, zero_mul]) (by simp), h1, one_mul]

theorem ratio_ge (ρ : Fin n → Profile n k → ℝ) (x : AllocRule n k) (s : Profile n k) :
    1 / ∑ i, x i s * ρ i s ≤ ratioD ρ x := by
  unfold ratioD ratioV
  exact le_ciSup (f := fun s => 1 / ∑ i, x i s * ρ i s) (Set.finite_range _).bddAbove s

end InterdepComplexity.L43

open InterdepComplexity InterdepComplexity.L43 in
theorem solution {n k : ℕ} (ρ : Fin n → Profile n k → ℝ) (hρ : ∀ i s, 0 < ρ i s)
    (σ : SignalOrders n k) (γ : ℝ) (hγ : 1 ≤ γ) :
    (∃ x ∈ detTruthful σ, ratioD ρ x ≤ γ) ↔
      ∃ a : Fin n → Profile n k → Bool, DetSatFormula ρ σ γ a := by
  constructor
  · rintro ⟨x, ⟨⟨hx0, hx1, hxm⟩, hdet⟩, hr⟩
    -- the selected agent
    have hsel : ∀ s, ∃ i, x i s = 1 := by
      intro s
      by_contra h
      push Not at h
      have : ∑ i, x i s = 0 := Finset.sum_eq_zero fun i _ => (hdet i s).resolve_right (h i)
      rw [hx1 s] at this; norm_num at this
    have huniq : ∀ s i j, i ≠ j → x i s = 1 → x j s = 1 → False := by
      intro s i j hij hi hj
      have h2 : x i s + x j s ≤ ∑ l, x l s := by
        rw [← Finset.sum_pair (f := fun l => x l s) hij]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun l _ _ => hx0 l s)
      rw [hx1 s, hi, hj] at h2; norm_num at h2
    refine ⟨fun i s => decide (x i s = 1), fun s => ?_, fun s i j hij => ?_,
      fun i r t t' h => ?_, fun s i hlt => ?_⟩
    · obtain ⟨i, hi⟩ := hsel s; exact ⟨i, by simp [hi]⟩
    · by_cases hi : x i s = 1
      · by_cases hj : x j s = 1
        · exact (huniq s i j hij hi hj).elim
        · simp [hj]
      · simp [hi]
    · have hm := hxm i r t t' h
      by_cases ht : x i (join i t r) = 1
      · have : x i (join i t' r) = 1 := by
          rcases hdet i (join i t' r) with e | e
          · rw [ht, e] at hm; norm_num at hm
          · exact e
        simp [this]
      · simp [ht]
    · by_contra hc
      have hi : x i s = 1 := by simpa using hc
      have h0 : ∀ j, j ≠ i → x j s = 0 := fun j hj =>
        (hdet j s).resolve_right fun e => huniq s j i hj e hi
      have hge := ratio_ge ρ x s
      rw [sum_single x ρ s i hi h0] at hge
      have hρi := hρ i s
      have : γ < 1 / ρ i s := by
        rw [lt_div_iff₀ hρi]
        rw [lt_div_iff₀ (by linarith)] at hlt
        linarith
      linarith
  · rintro ⟨a, h1, h2, h3, h4⟩
    have hun : ∀ s i j, i ≠ j → a i s = true → a j s = false := by
      intro s i j hij hi
      have := h2 s i j hij
      simp [hi] at this; exact this
    let x : AllocRule n k := fun i s => if a i s then 1 else 0
    have hx0 : ∀ j s, j ≠ (h1 s).choose → x j s = 0 := by
      intro j s hj
      simp [x, hun s _ j (Ne.symm hj) (h1 s).choose_spec]
    have hx1 : ∀ s, x (h1 s).choose s = 1 := fun s => by simp [x, (h1 s).choose_spec]
    refine ⟨x, ⟨⟨fun i s => by simp only [x]; split_ifs <;> norm_num, fun s => ?_, ?_⟩,
      fun i s => by simp only [x]; split_ifs <;> simp⟩, ?_⟩
    · rw [Finset.sum_eq_single (h1 s).choose (fun j _ hj => hx0 j s hj) (by simp), hx1 s]
    · intro i r t t' h
      have := h3 i r t t' h
      simp only [x]
      by_cases ht : a i (join i t r) = true
      · simp [ht] at this; simp [ht, this]
      · have hf : a i (join i t r) = false := by simpa using ht
        rw [hf]; simp only [Bool.false_eq_true, if_false]; split_ifs <;> norm_num
    · unfold ratioD ratioV
      apply Real.iSup_le _ (by linarith)
      intro s
      rw [sum_single x ρ s _ (hx1 s) (hx0 · s)]
      have hρi := hρ (h1 s).choose s
      have hge : 1 / γ ≤ ρ (h1 s).choose s := by
        by_contra hc
        push Not at hc
        have := h4 s _ hc
        rw [(h1 s).choose_spec] at this; exact Bool.noConfusion this
      rw [div_le_iff₀ hρi]
      rw [div_le_iff₀ (by linarith)] at hge
      linarith
