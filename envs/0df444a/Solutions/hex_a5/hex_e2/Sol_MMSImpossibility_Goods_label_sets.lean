-- Prove2me | solution 1 for MMSImpossibility.Goods.label_sets
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:04:24.627015+00:00
-- url     : https://prove2.me/submissions/8fde8400-cfdf-44a7-9274-e2d2436640c4

import Mathlib
import Definitions.hex_4e.hex_1c.Def_MMSImpossibility_Goods_Instance

namespace MMSImpossibility.Goods.LNAux

open MMSImpossibility.Goods

/-- the labelling map `h ↦ 2h + a_h` -/
def lab {k : ℕ} (a : Fin k → Fin 2) (h : Fin k) : Fin (2 * k) :=
  ⟨2 * h.val + (a h).val, by have := h.isLt; have := (a h).isLt; omega⟩

lemma labelSet_eq {k : ℕ} (a : Fin k → Fin 2) : labelSet a = Finset.univ.image (lab a) := rfl

lemma lab_eq_iff {k : ℕ} (a b : Fin k → Fin 2) (h h' : Fin k) :
    lab a h = lab b h' ↔ h = h' ∧ a h = b h' := by
  constructor
  · intro e
    have e' : 2 * h.val + (a h).val = 2 * h'.val + (b h').val := congrArg Fin.val e
    have ha := (a h).isLt; have hb := (b h').isLt
    have h1 : h.val = h'.val := by omega
    have h2 : (a h).val = (b h').val := by omega
    exact ⟨Fin.ext h1, Fin.ext h2⟩
  · rintro ⟨rfl, e⟩; simp [lab, e]

lemma lab_injective {k : ℕ} (a : Fin k → Fin 2) : Function.Injective (lab a) := by
  intro h h' e; exact ((lab_eq_iff a a h h').1 e).1

lemma card_labelSet {k : ℕ} (a : Fin k → Fin 2) : (labelSet a).card = k := by
  rw [labelSet_eq, Finset.card_image_of_injective _ (lab_injective a)]; simp

lemma sum_labelSet {k : ℕ} (a : Fin k → Fin 2) (ha : a ∈ balancedWords k) :
    ∑ j ∈ labelSet a, (j : ℕ) = k * (k - 1) + k / 2 := by
  rw [labelSet_eq, Finset.sum_image (fun x _ y _ e => lab_injective a e)]
  simp only [lab]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hb : ∑ h : Fin k, ((a h : Fin 2) : ℕ) = k / 2 := by
    simpa [balancedWords] using ha
  rw [hb]
  have hs : ∑ h : Fin k, (h : ℕ) = ∑ i ∈ Finset.range k, i := Fin.sum_univ_eq_sum_range (fun i => i) k
  rw [hs]
  have := Finset.sum_range_id_mul_two k
  congr 1
  linarith

lemma sdiff_labelSet {k : ℕ} (a b : Fin k → Fin 2) :
    labelSet a \ labelSet b = (Finset.univ.filter (fun h => a h ≠ b h)).image (lab a) := by
  ext j
  simp only [labelSet_eq, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_filter]
  constructor
  · rintro ⟨⟨h, rfl⟩, hn⟩
    refine ⟨h, fun e => hn ⟨h, ?_⟩, rfl⟩
    exact (lab_eq_iff b a h h).2 ⟨rfl, e.symm⟩
  · rintro ⟨h, hne, rfl⟩
    refine ⟨⟨h, rfl⟩, ?_⟩
    rintro ⟨h', e⟩
    have := (lab_eq_iff b a h' h).1 e
    obtain ⟨rfl, e2⟩ := this
    exact hne e2.symm

lemma card_sdiff_labelSet {k : ℕ} (a b : Fin k → Fin 2) :
    (labelSet a \ labelSet b).card = hammingDist a b := by
  rw [sdiff_labelSet, Finset.card_image_of_injective _ (lab_injective a)]
  rfl

end MMSImpossibility.Goods.LNAux

open MMSImpossibility.Goods MMSImpossibility.Goods.LNAux in
theorem solution (n : ℕ) (hn : 2 ^ 16 ≤ n) :
    (∀ a ∈ balancedWords (kOf n),
      (labelSet a).card = kOf n ∧
      ∑ j ∈ labelSet a, (j : ℕ) = kOf n * (kOf n - 1) + kOf n / 2) ∧
    (∀ a b : Fin (kOf n) → Fin 2, (labelSet a \ labelSet b).card = hammingDist a b) ∧
    (∀ C : Finset (Fin (kOf n) → Fin 2), C ⊆ balancedWords (kOf n) →
      (∀ a ∈ C, ∀ b ∈ C, a ≠ b → kOf n ≤ 4 * hammingDist a b) →
      ∀ a ∈ C, ∀ b ∈ C, a ≠ b → ((kOf n : ℝ) / 4 ≤ ((labelSet a \ labelSet b).card : ℝ))) := by
  refine ⟨fun a ha => ⟨card_labelSet a, sum_labelSet a ha⟩, card_sdiff_labelSet, ?_⟩
  intro C _ hC a ha b hb hab
  rw [card_sdiff_labelSet]
  have h := hC a ha b hb hab
  have h' : ((kOf n : ℕ) : ℝ) ≤ 4 * (hammingDist a b : ℝ) := by exact_mod_cast h
  linarith
