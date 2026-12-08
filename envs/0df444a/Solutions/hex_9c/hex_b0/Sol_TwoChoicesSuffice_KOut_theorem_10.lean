-- Prove2me | solution 1 for TwoChoicesSuffice.KOut.theorem_10
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-08T14:16:02.645474+00:00
-- url     : https://prove2.me/submissions/55b1acb2-ca4a-4a67-b870-44f5a8440836

import Mathlib
import Definitions.hex_64.hex_d3.Def_TwoChoicesSuffice_KOut_Sampling
import Definitions.hex_4d.hex_63.Def_TwoChoicesSuffice_KOut_Potentials
import Definitions.hex_1b.hex_fb.Def_TwoChoicesSuffice_KOut_Leaders
import Theorems.hex_40.hex_ea.Thm_TwoChoicesSuffice_KOut_lemma_11
import Theorems.hex_4b.hex_35.Thm_TwoChoicesSuffice_KOut_lemma_6

open scoped Classical

namespace TwoChoicesSuffice.KOut

private lemma prefixGraph_cast {V : Type*} [Fintype V] (G : SimpleGraph V) {k₁ k₂ : ℕ}
    (σ₁ : V → Fin k₁ → V) (σ₂ : V → Fin k₂ → V) (r : ℕ)
    (h : ∀ v (i : Fin k₁) (j : Fin k₂), i.val = j.val → i.val < r → σ₁ v i = σ₂ v j)
    (hr₁ : r ≤ k₁) (hr₂ : r ≤ k₂) :
    prefixGraph G σ₁ r = prefixGraph G σ₂ r := by
  ext u w
  simp only [prefixGraph, choiceGraph]
  constructor
  · rintro ⟨hadj, ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩⟩
    · refine ⟨hadj, Or.inl ⟨⟨i.val, lt_of_lt_of_le hi hr₂⟩, hi, ?_⟩⟩
      rw [← h u i ⟨i.val, lt_of_lt_of_le hi hr₂⟩ rfl hi, heq]
    · refine ⟨hadj, Or.inr ⟨⟨i.val, lt_of_lt_of_le hi hr₂⟩, hi, ?_⟩⟩
      rw [← h w i ⟨i.val, lt_of_lt_of_le hi hr₂⟩ rfl hi, heq]
  · rintro ⟨hadj, ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩⟩
    · refine ⟨hadj, Or.inl ⟨⟨j.val, lt_of_lt_of_le hj hr₁⟩, hj, ?_⟩⟩
      rw [h u ⟨j.val, lt_of_lt_of_le hj hr₁⟩ j rfl hj, heq]
    · refine ⟨hadj, Or.inr ⟨⟨j.val, lt_of_lt_of_le hj hr₁⟩, hj, ?_⟩⟩
      rw [h w ⟨j.val, lt_of_lt_of_le hj hr₁⟩ j rfl hj, heq]

private lemma augTwoOut_eq_prefix {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    {k : ℕ} (hk : 3 ≤ k) (σ : V → Fin k → V) :
    augTwoOut G σ =
      augTwoOut G (fun v (i : Fin 3) => σ v ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) := by
  unfold augTwoOut
  have hp : prefixGraph G σ 2 =
      prefixGraph G (fun v (i : Fin 3) => σ v ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) 2 :=
    prefixGraph_cast G _ _ 2 (fun v i j hij _ => by congr 1; exact Fin.ext hij) (by omega) (by omega)
  have ht : thirdChoice σ =
      thirdChoice (fun v (i : Fin 3) => σ v ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) := by
    ext v
    simp [thirdChoice, Nat.lt_of_lt_of_le (by decide : 2 < 3) hk]
  rw [hp, ht]

private lemma kOutExpect_prefix_three {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (hk : 3 ≤ k) (g : (V → Fin 3 → V) → ℝ) :
    kOutExpect G k (fun σ => g (fun v (i : Fin 3) => σ v ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)) =
      kOutExpect G 3 g := by
  let restSet : Finset (V → Fin (k - 3) → V) :=
    Fintype.piFinset fun v => Fintype.piFinset fun _ : Fin (k - 3) => choiceSet G v
  have hrest_ne : restSet.Nonempty :=
    Fintype.piFinset_nonempty.2 fun v =>
      Fintype.piFinset_nonempty.2 fun _ => choiceSet_nonempty G v
  let split : (V → Fin k → V) → (V → Fin 3 → V) × (V → Fin (k - 3) → V) :=
    fun σ => (fun v i => σ v ⟨i.val, lt_of_lt_of_le i.isLt hk⟩,
              fun v j => σ v ⟨3 + j.val, by omega⟩)
  let merge : (V → Fin 3 → V) × (V → Fin (k - 3) → V) → (V → Fin k → V) :=
    fun p v i => if hi : i.val < 3 then p.1 v ⟨i.val, hi⟩ else p.2 v ⟨i.val - 3, by omega⟩
  have h_mem : ∀ σ ∈ outcomes G k, split σ ∈ outcomes G 3 ×ˢ restSet := by
    intro σ hσ
    simp only [outcomes, restSet, Finset.mem_product, Fintype.mem_piFinset] at hσ ⊢
    exact ⟨fun v i => hσ v ⟨i.val, lt_of_lt_of_le i.isLt hk⟩,
           fun v j => hσ v ⟨3 + j.val, by omega⟩⟩
  have h_inj : ∀ σ₁ ∈ outcomes G k, ∀ σ₂ ∈ outcomes G k, split σ₁ = split σ₂ → σ₁ = σ₂ := by
    intro σ₁ _ σ₂ _ h
    ext v i
    by_cases hi : i.val < 3
    · have := congr_fun (congr_fun (congr_arg Prod.fst h) v) ⟨i.val, hi⟩
      simpa using this
    · have h2 := congr_fun (congr_fun (congr_arg Prod.snd h) v) ⟨i.val - 3, by omega⟩
      simp only [split] at h2
      have hidx : (⟨3 + (i.val - 3), by omega⟩ : Fin k) = i := Fin.ext (by simp; omega)
      simpa [hidx] using h2
  have h_surj : ∀ p ∈ outcomes G 3 ×ˢ restSet, ∃ σ, ∃ (_ : σ ∈ outcomes G k), split σ = p := by
    rintro ⟨σ₁, σ₂⟩ hp
    simp only [outcomes, restSet, Finset.mem_product, Fintype.mem_piFinset] at hp
    refine ⟨merge (σ₁, σ₂), ?_, ?_⟩
    · simp only [outcomes, Fintype.mem_piFinset]
      intro v i
      by_cases hi : i.val < 3
      · simp [merge, hi, hp.1 v ⟨i.val, hi⟩]
      · simp [merge, hi, hp.2 v ⟨i.val - 3, by omega⟩]
    · ext v i
      · simp [split, merge, i.isLt]
      · simp [split, merge, show ¬ (3 + i.val < 3) by omega]
  have hsum : ∑ σ ∈ outcomes G k,
      g (fun v (i : Fin 3) => σ v ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) =
      (restSet.card : ℝ) * ∑ τ ∈ outcomes G 3, g τ := by
    rw [Finset.sum_bij (fun σ _ => split σ) h_mem h_inj h_surj (g := fun p => g p.1) (fun _ _ => rfl)]
    rw [Finset.sum_product, Finset.sum_comm]
    simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  have hcard : ((outcomes G k).card : ℝ) = (restSet.card : ℝ) * ((outcomes G 3).card : ℝ) := by
    have hc := Finset.card_bij (fun σ _ => split σ) h_mem h_inj h_surj
    rw [hc, Finset.card_product]
    push_cast
    ring
  unfold kOutExpect
  rw [hsum, hcard]
  have hrpos : (restSet.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hrest_ne.card_pos.ne'
  rw [mul_div_mul_left _ _ hrpos]

end TwoChoicesSuffice.KOut

open TwoChoicesSuffice.KOut in
theorem solution {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) (hk : 3 ≤ k) :
    kOutExpect G k (fun σ => (crossingCount G (prefixGraph G σ k) : ℝ)) ≤
      6 * (Fintype.card V : ℝ) / ((k : ℝ) - 2) := by
  let : LinearOrder V := linearOrderOfSTO WellOrderingRel
  have h11 := TwoChoicesSuffice.KOut.lemma_11 G k hk
  have h6 := TwoChoicesSuffice.KOut.lemma_6 G
  have heq : kOutExpect G k (fun σ => (degPotential G (augTwoOut G σ) : ℝ)) =
      kOutExpect G 3 (fun σ => (degPotential G (augTwoOut G σ) : ℝ)) := by
    have hfn : (fun σ => (degPotential G (augTwoOut G σ) : ℝ)) =
        (fun σ => (degPotential G (augTwoOut G
          (fun v (i : Fin 3) => σ v ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)) : ℝ)) := by
      ext σ
      rw [← augTwoOut_eq_prefix G hk σ]
    rw [hfn]
    exact kOutExpect_prefix_three G hk (fun τ => (degPotential G (augTwoOut G τ) : ℝ))
  rw [heq] at h11
  have hkm2 : (0 : ℝ) < (k : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  rw [le_div_iff₀ hkm2]
  linarith
