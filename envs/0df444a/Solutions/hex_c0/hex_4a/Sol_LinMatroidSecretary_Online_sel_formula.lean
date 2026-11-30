-- Prove2me | solution 1 for LinMatroidSecretary.Online.sel_formula
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:00:26.481536+00:00
-- url     : https://prove2.me/submissions/36c0953a-fcac-4638-82b0-5471353d0cd5

import Mathlib
import Theorems.hex_ef.hex_7d.Thm_LinMatroidSecretary_Online_lemma_3
import Theorems.hex_20.hex_fa.Thm_LinMatroidSecretary_Online_prob_facts
import Theorems.hex_1f.hex_49.Thm_LinMatroidSecretary_Online_alg1_accept
import Theorems.hex_ed.hex_d1.Thm_LinMatroidSecretary_Online_opt_facts
import Theorems.hex_3b.hex_75.Thm_OrdinalMSP_Forbidden_lemma_4

open LinMatroidSecretary.Online

namespace SELAux

set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] {d n : ℕ} {R : Type*} [Fintype R] [LinearOrder R]

theorem prob_congr' (π : Policy n d F) (v : R → Fin d → F)
    (A B : (Fin n ≃ R) → (Fin n → Bool) → Prop)
    (h : ∀ σ b, A σ b ↔ B σ b) : prob π v A = prob π v B := by
  have : A = B := funext fun σ => funext fun b => propext (h σ b)
  rw [this]

theorem prob_false' (π : Policy n d F) (v : R → Fin d → F)
    (A : (Fin n ≃ R) → (Fin n → Bool) → Prop)
    (h : ∀ σ b, ¬ A σ b) : prob π v A = 0 := by
  unfold prob
  rw [Finset.sum_eq_zero, mul_zero]
  intro σ _
  apply Finset.sum_eq_zero
  intro b _
  rw [if_neg (h σ b)]

theorem prob_partition (π : Policy n d F) (v : R → Fin d → F)
    (A : (Fin n ≃ R) → (Fin n → Bool) → Prop)
    {β : Type*} [Fintype β] (f : (Fin n ≃ R) → (Fin n → Bool) → β) :
    prob π v A = ∑ x : β, prob π v (fun σ b => f σ b = x ∧ A σ b) := by
  classical
  unfold prob
  rw [← Finset.mul_sum]
  congr 1
  symm
  rw [Finset.sum_comm (s := (Finset.univ : Finset β))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset β))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single (f σ b)]
  · by_cases hA : A σ b
    · rw [if_pos hA, if_pos ⟨rfl, hA⟩]
    · rw [if_neg hA, if_neg (fun h => hA h.2)]
  · intro x _ hx
    rw [if_neg (fun h => hx h.1.symm)]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem card_prefixSet (σ : Fin n ≃ R) (m : ℕ) (hm : m ≤ n) :
    (prefixSet σ m).card = m := by
  unfold prefixSet
  rw [Finset.card_image_of_injective _ σ.injective, Fin.card_filter_val_lt]
  omega

theorem mem_prefixSet (σ : Fin n ≃ R) (t : Fin n) : σ t ∈ prefixSet σ ((t : ℕ) + 1) := by
  unfold prefixSet
  exact Finset.mem_image.2 ⟨t, by simp, rfl⟩

theorem arith (k N : ℕ) (c : ℝ) :
    ∑ t ∈ Finset.range N, (if t + 1 ≤ k then (0:ℝ) else (k:ℝ) / (t:ℝ) * c) =
      c * ∑ i ∈ Finset.Icc (k + 1) N, (k : ℝ) / ((i : ℝ) - 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : k ≤ N
    · rw [Finset.sum_Icc_succ_top (by omega), if_neg (by omega)]
      have : ((((N + 1 : ℕ)) : ℝ) - 1) = (N : ℝ) := by push_cast; ring
      rw [this]; ring
    · rw [if_pos (by omega)]
      have h1 : Finset.Icc (k+1) (N+1) = ∅ := Finset.Icc_eq_empty (by omega)
      have h2 : Finset.Icc (k+1) N = ∅ := Finset.Icc_eq_empty (by omega)
      rw [h1, h2]; simp

end SELAux

open SELAux in
theorem solution (F : Type*) [Field F] [Fintype F] (d n k : ℕ) (hk : 1 ≤ k) (hkn : k < n)
    {R : Type*} [Fintype R] [LinearOrder R] (hR : Fintype.card R = n) (v : R → Fin d → F)
    (e : R) (he : e ∈ OPT F v Finset.univ) :
    selProb (alg1 (n := n) k) v e =
      (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc (k + 1) n, (k : ℝ) / ((i : ℝ) - 1) := by
  set π : Policy n d F := alg1 (n := n) k with hπ
  have L3 := lemma_3 F d n k hk hkn hR v π hπ
  have PF := prob_facts hR π v
  have hE := (opt_facts (F := F) v).1
  have her : ∀ X : Finset R, e ∈ X → e ∈ OPT F v X := fun X hX =>
    OrdinalMSP.Forbidden.lemma_4 (linMatroid (F := F) v) hE X (Finset.mem_inter.2 ⟨he, hX⟩)
  -- per-step probabilities
  have step : ∀ t : Fin n, prob π v (fun σ b => σ t = e ∧ b t = true) =
      if (t : ℕ) + 1 ≤ k then 0 else (k : ℝ) / ((t : ℕ) : ℝ) * (1 / (n : ℝ)) := by
    intro t
    by_cases ht : (t : ℕ) + 1 ≤ k
    · rw [if_pos ht]
      have h4 := (PF.2.2.2.1 t (fun σ _ => σ t = e) (fun _ _ _ _ => Iff.rfl) 0
        (fun σ b _ => by rw [hπ, alg1_accept, if_pos ht])).1
      rw [h4, zero_mul]
    · rw [if_neg ht]
      rw [prob_partition π v _ (fun σ _ => prefixSet σ ((t : ℕ) + 1))]
      have key : ∀ X : Finset R,
          prob π v (fun σ b => prefixSet σ ((t : ℕ) + 1) = X ∧ σ t = e ∧ b t = true) =
            (k : ℝ) / ((t : ℕ) : ℝ) *
              prob π v (fun σ b => prefixSet σ ((t : ℕ) + 1) = X ∧ σ t = e) := by
        intro X
        by_cases hX : e ∈ X ∧ X.card = (t : ℕ) + 1
        · have h := (L3.2.2 X).2.2.2.1 (by omega) e (her X hX.1) t hX.2.symm
          rw [hX.2] at h
          rw [h]
          congr 1
          push_cast; ring_nf
        · have hne : ∀ σ : Fin n ≃ R, prefixSet σ ((t : ℕ) + 1) = X → σ t = e → False := by
            intro σ h1 h2
            apply hX
            refine ⟨?_, ?_⟩
            · rw [← h1, ← h2]; exact mem_prefixSet σ t
            · rw [← h1]; exact card_prefixSet σ _ (by omega)
          rw [prob_false' π v _ (fun σ b h => hne σ h.1 h.2.1),
            prob_false' π v _ (fun σ b h => hne σ h.1 h.2), mul_zero]
      simp_rw [key]
      rw [← Finset.mul_sum, ← prob_partition π v (fun σ _ => σ t = e)
        (fun σ _ => prefixSet σ ((t : ℕ) + 1)), PF.2.1 t e]
  -- decompose the selection event by arrival position
  have hsel : selProb π v e = ∑ t : Fin n, prob π v (fun σ b => σ t = e ∧ b t = true) := by
    unfold selProb
    rw [prob_partition π v _ (fun σ _ => σ.symm e)]
    refine Finset.sum_congr rfl fun t _ => ?_
    apply prob_congr'
    intro σ b
    unfold alg
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.symm_apply_eq]
    constructor
    · rintro ⟨h1, s, hs, rfl⟩
      have : s = t := σ.injective h1
      subst this; exact ⟨rfl, hs⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1.symm, t, h2, h1⟩
  rw [hsel]
  simp_rw [step]
  rw [Fin.sum_univ_eq_sum_range (fun t => if t + 1 ≤ k then (0:ℝ)
    else (k : ℝ) / (t : ℝ) * (1 / (n : ℝ))) n]
  exact arith k n _
