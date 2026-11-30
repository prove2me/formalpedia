-- Prove2me | solution 1 for FoundationsML.MultiClass.ovo_is_ecoc_instance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:25:15.74597+00:00
-- url     : https://prove2.me/submissions/27a54da5-03e3-47d9-8dcb-0381e49a5089

import Mathlib

theorem solution {k : ℕ} (g : {p : Fin k × Fin k // p.1 < p.2} → ℝ) :
    (∀ l : Fin k,
      ∑ p, (1 - Real.sign ((if l = p.1.1 then (-1 : ℝ) else if l = p.1.2 then 1 else 0) * g p)) / 2 =
        (Fintype.card {p : Fin k × Fin k // p.1 < p.2} : ℝ) / 2 - (1 / 2) * ∑ l' : Fin k,
          (if h : l < l' then Real.sign (-g ⟨(l, l'), h⟩)
            else if h' : l' < l then Real.sign (g ⟨(l', l), h'⟩) else 0)) ∧
    (∀ l : Fin k,
      (∀ l' : Fin k,
        ∑ p, (1 - Real.sign ((if l = p.1.1 then (-1 : ℝ) else if l = p.1.2 then 1 else 0) * g p)) / 2 ≤
        ∑ p, (1 - Real.sign ((if l' = p.1.1 then (-1 : ℝ) else if l' = p.1.2 then 1 else 0) * g p)) / 2) ↔
      (∀ l' : Fin k,
        ∑ b : Fin k, (if h : l' < b then Real.sign (-g ⟨(l', b), h⟩)
            else if h' : b < l' then Real.sign (g ⟨(b, l'), h'⟩) else 0) ≤
        ∑ b : Fin k, (if h : l < b then Real.sign (-g ⟨(l, b), h⟩)
            else if h' : b < l then Real.sign (g ⟨(b, l), h'⟩) else 0))) := by
  set G : Fin k × Fin k → ℝ := fun q => if h : q.1 < q.2 then g ⟨q, h⟩ else 0 with hG
  have hGp : ∀ p : {p : Fin k × Fin k // p.1 < p.2}, g p = G p.1 := by
    intro p; simp [hG, p.2]
  have hV : ∀ l b : Fin k, (if h : l < b then Real.sign (-g ⟨(l, b), h⟩)
      else if h' : b < l then Real.sign (g ⟨(b, l), h'⟩) else 0) =
      (if l < b then Real.sign (-G (l, b)) else 0) + (if b < l then Real.sign (G (b, l)) else 0) := by
    intro l b
    by_cases h1 : l < b
    · have : ¬ b < l := fun h => lt_asymm h1 h
      simp [h1, this, hG]
    · by_cases h2 : b < l
      · simp [h1, h2, hG]
      · simp [h1, h2]
  have core : ∀ l : Fin k,
      ∑ p : {p : Fin k × Fin k // p.1 < p.2},
        Real.sign ((if l = p.1.1 then (-1 : ℝ) else if l = p.1.2 then 1 else 0) * g p) =
      ∑ b : Fin k, (if h : l < b then Real.sign (-g ⟨(l, b), h⟩)
          else if h' : b < l then Real.sign (g ⟨(b, l), h'⟩) else 0) := by
    intro l
    set T : Fin k × Fin k → ℝ := fun q =>
      Real.sign ((if l = q.1 then (-1 : ℝ) else if l = q.2 then 1 else 0) * G q) with hT
    have h1 : ∑ p : {p : Fin k × Fin k // p.1 < p.2},
        Real.sign ((if l = p.1.1 then (-1 : ℝ) else if l = p.1.2 then 1 else 0) * g p) =
        ∑ p : {p : Fin k × Fin k // p.1 < p.2}, T p.1 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hGp]
    rw [h1, ← Finset.sum_subtype (Finset.univ.filter (fun q : Fin k × Fin k => q.1 < q.2))
      (by simp) T, Finset.sum_filter, Fintype.sum_prod_type]
    have hpt : ∀ a b : Fin k, (if a < b then T (a, b) else 0) =
        (if a = l then (if l < b then Real.sign (-G (l, b)) else 0) else 0) +
        (if b = l then (if a < l then Real.sign (G (a, l)) else 0) else 0) := by
      intro a b
      by_cases hab : a < b
      · by_cases hal : a = l
        · subst hal
          have : b ≠ a := ne_of_gt hab
          simp [hT, hab, this, Ne.symm this]
        · by_cases hbl : b = l
          · subst hbl
            simp [hT, hab, hal, Ne.symm hal]
          · simp [hT, hab, hal, hbl, Ne.symm hal, Ne.symm hbl]
      · by_cases hal : a = l
        · subst hal; simp [hab]
        · by_cases hbl : b = l
          · subst hbl; simp [hab]
          · simp [hab, hal, hbl]
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (by simp)]
    simp only [if_pos rfl, if_true, hV, Finset.sum_add_distrib]
  have hobj : ∀ l : Fin k,
      ∑ p, (1 - Real.sign ((if l = p.1.1 then (-1 : ℝ) else if l = p.1.2 then 1 else 0) * g p)) / 2 =
        (Fintype.card {p : Fin k × Fin k // p.1 < p.2} : ℝ) / 2 - (1 / 2) * ∑ l' : Fin k,
          (if h : l < l' then Real.sign (-g ⟨(l, l'), h⟩)
            else if h' : l' < l then Real.sign (g ⟨(l', l), h'⟩) else 0) := by
    intro l
    rw [← core l, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    ring
  refine ⟨hobj, fun l => ?_⟩
  simp only [hobj]
  constructor
  · intro h l'; have := h l'; linarith
  · intro h l'; have := h l'; linarith
