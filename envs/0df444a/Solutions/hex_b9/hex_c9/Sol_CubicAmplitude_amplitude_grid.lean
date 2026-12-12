-- Prove2me | solution 1 for CubicAmplitude.amplitude_grid
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-12T10:37:01.274008+00:00
-- url     : https://prove2.me/submissions/3f72338f-23fc-43e6-bbca-760a06d0d1ca

import Mathlib

open scoped BigOperators
open Finset

namespace CubicAmplitude

private lemma sq_le_of_sameSign {x y z : ℝ} (hs : x + y + z = 0) (hxy : 0 ≤ x * y) :
    x ^ 2 + y ^ 2 ≤ z ^ 2 := by
  have he : (x + y) ^ 2 = z ^ 2 := by
    rw [show x + y = -z by linarith, neg_sq]
  nlinarith

private lemma sq_le_four {x y z s : ℝ} (hs : x + y + z = 0)
    (hq : x ^ 2 + y ^ 2 + z ^ 2 = 6 * s) : x ^ 2 ≤ 4 * s := by
  have he : (y + z) ^ 2 = x ^ 2 := by
    rw [show y + z = -x by linarith, neg_sq]
  nlinarith [sq_nonneg (y-z)]

private lemma some_strong {x y z s : ℝ} (hs0 : 0 ≤ s)
    (hs : x + y + z = 0) (hq : x ^ 2 + y ^ 2 + z ^ 2 = 6 * s) :
    Real.sqrt (3 * s) ≤ |x| ∨ Real.sqrt (3 * s) ≤ |y| ∨ Real.sqrt (3 * s) ≤ |z| := by
  by_contra! h
  have sq_lt {v : ℝ} (hv : |v| < Real.sqrt (3 * s)) : v ^ 2 < 3 * s := by
    simpa only [sq_abs, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 3 * s)] using
      (sq_lt_sq₀ (abs_nonneg v) (Real.sqrt_nonneg (3 * s))).mpr hv
  have hl := sq_lt h.1
  have hm := sq_lt h.2.1
  have hr := sq_lt h.2.2
  have hsame : 0 ≤ x * y ∨ 0 ≤ x * z ∨ 0 ≤ y * z := by
    rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy <;>
      rcases le_or_gt 0 z with hz | hz
    all_goals
      first
      | exact Or.inl (mul_nonneg hx hy)
      | exact Or.inr (Or.inl (mul_nonneg hx hz))
      | exact Or.inr (Or.inr (mul_nonneg hy hz))
      | exact Or.inl (mul_nonneg_of_nonpos_of_nonpos hx.le hy.le)
      | exact Or.inr (Or.inl (mul_nonneg_of_nonpos_of_nonpos hx.le hz.le))
      | exact Or.inr (Or.inr (mul_nonneg_of_nonpos_of_nonpos hy.le hz.le))
  rcases hsame with hxy | hxz | hyz
  · linarith [sq_le_of_sameSign hs hxy]
  · linarith [sq_le_of_sameSign (z := y) (by linarith) hxz]
  · linarith [sq_le_of_sameSign (z := x) (by linarith) hyz]

private lemma some_two_medium {x y z s : ℝ} (hs0 : 0 ≤ s)
    (hs : x + y + z = 0) (hq : x ^ 2 + y ^ 2 + z ^ 2 = 6 * s) :
    (Real.sqrt s ≤ |x| ∧ Real.sqrt s ≤ |y|) ∨
    (Real.sqrt s ≤ |x| ∧ Real.sqrt s ≤ |z|) ∨
    (Real.sqrt s ≤ |y| ∧ Real.sqrt s ≤ |z|) := by
  have sq_lt {v : ℝ} (hv : ¬ Real.sqrt s ≤ |v|) : v ^ 2 < s := by
    simpa only [sq_abs, Real.sq_sqrt hs0] using
      (sq_lt_sq₀ (abs_nonneg v) (Real.sqrt_nonneg s)).mpr (lt_of_not_ge hv)
  have hl := sq_le_four hs hq
  have hm := sq_le_four (x := y) (y := z) (z := x) (s := s) (by linarith) (by linarith)
  have hr := sq_le_four (x := z) (y := x) (z := y) (s := s) (by linarith) (by linarith)
  by_cases hx : Real.sqrt s ≤ |x| <;> by_cases hy : Real.sqrt s ≤ |y| <;>
    by_cases hz : Real.sqrt s ≤ |z|
  all_goals first
    | exact Or.inl ⟨hx,hy⟩
    | exact Or.inr (Or.inl ⟨hx,hz⟩)
    | exact Or.inr (Or.inr ⟨hy,hz⟩)
    | exfalso; linarith [sq_lt hx, sq_lt hy]
    | exfalso; linarith [sq_lt hx, sq_lt hz]
    | exfalso; linarith [sq_lt hy, sq_lt hz]

/-- There is a strong coordinate and a distinct medium coordinate in a zero-sum triple. -/
theorem strong_medium (v : Fin 3 → ℝ) (s : ℝ) (hs0 : 0 ≤ s)
    (hs : ∑ i, v i = 0) (hq : ∑ i, v i ^ 2 = 6 * s) :
    ∃ i j : Fin 3, i ≠ j ∧ Real.sqrt (3 * s) ≤ |v i| ∧ Real.sqrt s ≤ |v j| := by
  rw [Fin.sum_univ_three] at hs hq
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, Real.sqrt (3 * s) ≤ |v i| := by
    rcases some_strong hs0 hs hq with h | h | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  obtain ⟨j, k, hjk, hj, hk⟩ : ∃ j k : Fin 3, j ≠ k ∧
      Real.sqrt s ≤ |v j| ∧ Real.sqrt s ≤ |v k| := by
    rcases some_two_medium hs0 hs hq with h | h | h
    · exact ⟨0,1,by decide,h⟩
    · exact ⟨0,2,by decide,h⟩
    · exact ⟨1,2,by decide,h⟩
  by_cases hij : i = j
  · exact ⟨i,k,hij ▸ hjk, hi, hk⟩
  · exact ⟨i,j,hij,hi,hj⟩

/-- The nine products of two real zero-sum triples contain four medium,
three stronger, and one strongest product, counted by position. -/
theorem amplitude_grid (v w : Fin 3 → ℝ) (s t : ℝ) (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hvs : ∑ i, v i = 0) (hws : ∑ i, w i = 0)
    (hvq : ∑ i, v i ^ 2 = 6 * s) (hwq : ∑ i, w i ^ 2 = 6 * t) :
    4 ≤ ((univ : Finset (Fin 3 × Fin 3)).filter
      (fun ij => Real.sqrt (s * t) ≤ |v ij.1 * w ij.2|)).card ∧
    3 ≤ ((univ : Finset (Fin 3 × Fin 3)).filter
      (fun ij => Real.sqrt (3 * (s * t)) ≤ |v ij.1 * w ij.2|)).card ∧
    1 ≤ ((univ : Finset (Fin 3 × Fin 3)).filter
      (fun ij => 3 * Real.sqrt (s * t) ≤ |v ij.1 * w ij.2|)).card := by
  classical
  obtain ⟨i, j, hij, hi, hj⟩ := strong_medium v s hs0 hvs hvq
  obtain ⟨k, l, hkl, hk, hl⟩ := strong_medium w t ht0 hws hwq
  have hmed (a b : Fin 3) (ha : Real.sqrt s ≤ |v a|) (hb : Real.sqrt t ≤ |w b|) :
      Real.sqrt (s * t) ≤ |v a * w b| := by
    rw [Real.sqrt_mul hs0, abs_mul]
    gcongr
  have his : Real.sqrt s ≤ |v i| := (Real.sqrt_le_sqrt (by linarith)).trans hi
  have hks : Real.sqrt t ≤ |w k| := (Real.sqrt_le_sqrt (by linarith)).trans hk
  have hstrong : 3 * Real.sqrt (s * t) ≤ |v i * w k| := by
    have hh : Real.sqrt (3 * s) * Real.sqrt (3 * t) ≤ |v i| * |w k| := by gcongr
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)] at hh
    rw [Real.sqrt_mul hs0, abs_mul]
    calc
      _ = (Real.sqrt 3 * Real.sqrt s) * (Real.sqrt 3 * Real.sqrt t) := by
        rw [show (Real.sqrt 3 * Real.sqrt s) * (Real.sqrt 3 * Real.sqrt t) =
          (Real.sqrt 3) ^ 2 * (Real.sqrt s * Real.sqrt t) by ring,
          Real.sq_sqrt (by norm_num)]
      _ ≤ _ := hh
  have hstrong' : Real.sqrt (3 * (s * t)) ≤ |v i * w k| := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    apply le_trans _ hstrong
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    nlinarith [Real.sqrt_nonneg 3]
  have hleft : Real.sqrt (3 * (s * t)) ≤ |v i * w l| := by
    rw [← mul_assoc, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 3 * s), abs_mul]
    gcongr
  have hright : Real.sqrt (3 * (s * t)) ≤ |v j * w k| := by
    rw [show 3 * (s * t) = s * (3 * t) by ring, Real.sqrt_mul hs0, abs_mul]
    gcongr
  constructor
  · have hsub : ({i,j} : Finset (Fin 3)).product {k,l} ⊆
        univ.filter (fun ab : Fin 3 × Fin 3 => Real.sqrt (s * t) ≤ |v ab.1 * w ab.2|) := by
      rintro ⟨a,b⟩ hab
      rw [product_eq_sprod, mem_product] at hab
      simp only [mem_filter, mem_univ, true_and]
      exact hmed a b (by rcases mem_insert.mp hab.1 with h | h <;> simp_all)
        (by rcases mem_insert.mp hab.2 with h | h <;> simp_all)
    simpa [card_product, hij, hkl] using card_le_card hsub
  · constructor
    · have hsub : ({(i,k),(i,l),(j,k)} : Finset (Fin 3 × Fin 3)) ⊆
          univ.filter (fun ab : Fin 3 × Fin 3 => Real.sqrt (3 * (s * t)) ≤ |v ab.1 * w ab.2|) := by
        intro ab hab
        simp only [mem_insert, mem_singleton] at hab
        rcases hab with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨mem_univ _, hstrong'⟩
        · exact mem_filter.mpr ⟨mem_univ _, hleft⟩
        · exact mem_filter.mpr ⟨mem_univ _, hright⟩
      simpa [hij, hkl, Prod.ext_iff] using card_le_card hsub
    · exact Nat.one_le_of_lt <| Finset.card_pos.mpr ⟨(i,k), mem_filter.mpr ⟨mem_univ _, hstrong⟩⟩

end CubicAmplitude

theorem solution (v w : Fin 3 → ℝ) (s t : ℝ) (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hvs : ∑ i, v i = 0) (hws : ∑ i, w i = 0)
    (hvq : ∑ i, v i ^ 2 = 6 * s) (hwq : ∑ i, w i ^ 2 = 6 * t) :
    4 ≤ ((univ : Finset (Fin 3 × Fin 3)).filter
      (fun ij => Real.sqrt (s * t) ≤ |v ij.1 * w ij.2|)).card ∧
    3 ≤ ((univ : Finset (Fin 3 × Fin 3)).filter
      (fun ij => Real.sqrt (3 * (s * t)) ≤ |v ij.1 * w ij.2|)).card ∧
    1 ≤ ((univ : Finset (Fin 3 × Fin 3)).filter
      (fun ij => 3 * Real.sqrt (s * t) ≤ |v ij.1 * w ij.2|)).card := by
  exact CubicAmplitude.amplitude_grid v w s t hs0 ht0 hvs hws hvq hwq
