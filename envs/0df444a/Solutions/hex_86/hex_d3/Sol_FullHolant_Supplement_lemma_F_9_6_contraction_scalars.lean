-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_9_6_contraction_scalars
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:47:45.760825+00:00
-- url     : https://prove2.me/submissions/0fbe02cf-78a9-4c6f-bd62-ac85f00c8179

import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

theorem solution :
    ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) 0 1 + (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 2) ∧
    (∀ u v : Fin 2,
      (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) u 0 * (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) 1 v +
        (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) u 1 * (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) 0 v =
      (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) u v) ∧
    (∀ n : ℕ, 6 ≤ n → ∀ e f : Finset (Fin n), e.card = 2 → f.card = 2 →
      ∃ g : Finset (Fin n), g.card = 2 ∧ Disjoint g e ∧ Disjoint g f) ∧
    (∀ n : ℕ, 6 ≤ n → ∀ lam : Finset (Fin n) → ℂ,
      (∀ e : Finset (Fin n), e.card = 2 → lam e ≠ 0) →
      (∀ e f : Finset (Fin n), e.card = 2 → f.card = 2 → Disjoint e f →
        lam e / lam f = 1 ∨ lam e / lam f = 2 ∨ lam e / lam f = 1 / 2) →
      ∀ e f : Finset (Fin n), e.card = 2 → f.card = 2 →
        ∃ r : ℝ, 0 < r ∧ lam e / lam f = (r : ℂ)) := by
  have common : ∀ n : ℕ, 6 ≤ n → ∀ e f : Finset (Fin n), e.card = 2 → f.card = 2 →
      ∃ g : Finset (Fin n), g.card = 2 ∧ Disjoint g e ∧ Disjoint g f := by
    intro n hn e f he hf
    have hu : (e ∪ f).card ≤ 4 := (Finset.card_union_le e f).trans (by omega)
    have hc : 2 ≤ (e ∪ f)ᶜ.card := by
      rw [Finset.card_compl, Fintype.card_fin]; omega
    obtain ⟨g, hg, hgc⟩ := Finset.exists_subset_card_eq hc
    refine ⟨g, hgc, ?_, ?_⟩
    · exact Finset.disjoint_of_subset_left hg
        (Finset.disjoint_of_subset_right Finset.subset_union_left disjoint_compl_left)
    · exact Finset.disjoint_of_subset_left hg
        (Finset.disjoint_of_subset_right Finset.subset_union_right disjoint_compl_left)
  refine ⟨by simp; norm_num, ?_, common, ?_⟩
  · intro u v; fin_cases u <;> fin_cases v <;> simp
  · intro n hn lam hne hrat e f he hf
    obtain ⟨g, hg, hge, hgf⟩ := common n hn e f he hf
    have pos : ∀ a b : Finset (Fin n), a.card = 2 → b.card = 2 → Disjoint a b →
        ∃ r : ℝ, 0 < r ∧ lam a / lam b = (r : ℂ) := by
      intro a b ha hb hab
      rcases hrat a b ha hb hab with h | h | h
      · exact ⟨1, one_pos, by rw [h]; simp⟩
      · exact ⟨2, two_pos, by rw [h]; simp⟩
      · exact ⟨1 / 2, by norm_num, by rw [h]; simp⟩
    obtain ⟨r₁, hr₁, h₁⟩ := pos e g he hg hge.symm
    obtain ⟨r₂, hr₂, h₂⟩ := pos g f hg hf hgf
    refine ⟨r₁ * r₂, mul_pos hr₁ hr₂, ?_⟩
    have hg0 := hne g hg
    have : lam e / lam f = (lam e / lam g) * (lam g / lam f) := by
      field_simp
    rw [this, h₁, h₂]; push_cast; ring
