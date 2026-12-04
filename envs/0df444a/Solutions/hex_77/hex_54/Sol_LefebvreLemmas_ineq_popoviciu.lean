-- Prove2me | solution 1 for LefebvreLemmas.ineq_popoviciu
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:48:26.59265+00:00
-- url     : https://prove2.me/submissions/b2395d8c-a904-4b4b-8ce4-95a2a19a1ce4

import Mathlib

set_option autoImplicit false

private lemma half (f : ℝ → ℝ) (hf : ConvexOn ℝ Set.univ f) (x y z : ℝ)
    (hxz : x ≤ z) (hyz : y ≤ z) (h1 : 2 * y ≤ x + z) (h2 : 2 * x ≤ y + z) :
    2 * (f ((x + y) / 2) + f ((y + z) / 2) + f ((z + x) / 2)) ≤
      f x + f y + f z + 3 * f ((x + y + z) / 3) := by
  have hxy : 2 * f ((x + y) / 2) ≤ f x + f y := by
    have := hf.2 (Set.mem_univ x) (Set.mem_univ y) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at this
    rw [show (x + y) / 2 = 1 / 2 * x + 1 / 2 * y by ring]
    linarith
  rcases eq_or_lt_of_le (show (x + y + z) / 3 ≤ z by linarith) with hsz | hsz
  · rw [show (x + y) / 2 = z by linarith, show (y + z) / 2 = z by linarith,
      show (z + x) / 2 = z by linarith, hsz, show x = z by linarith, show y = z by linarith]
    linarith
  · set s := (x + y + z) / 3 with hs
    have hd : 0 < z - s := by linarith
    set α := ((z + x) / 2 - s) / (z - s) with hα
    set β := ((y + z) / 2 - s) / (z - s) with hβ
    have hα0 : 0 ≤ α := div_nonneg (by linarith) hd.le
    have hα1 : 0 ≤ 1 - α := by
      rw [hα, sub_nonneg, div_le_one hd]; linarith
    have hβ0 : 0 ≤ β := div_nonneg (by linarith) hd.le
    have hβ1 : 0 ≤ 1 - β := by
      rw [hβ, sub_nonneg, div_le_one hd]; linarith
    have hsum : α + β = 1 / 2 := by
      rw [hα, hβ, ← add_div, div_eq_iff hd.ne', hs]; ring
    have cα := hf.2 (Set.mem_univ z) (Set.mem_univ s) hα0 hα1 (by ring)
    have cβ := hf.2 (Set.mem_univ z) (Set.mem_univ s) hβ0 hβ1 (by ring)
    simp only [smul_eq_mul] at cα cβ
    have eα : α * z + (1 - α) * s = (z + x) / 2 := by
      rw [hα]; field_simp; ring
    have eβ : β * z + (1 - β) * s = (y + z) / 2 := by
      rw [hβ]; field_simp; ring
    rw [eα] at cα
    rw [eβ] at cβ
    have key : α * f z + (1 - α) * f s + (β * f z + (1 - β) * f s) =
        (α + β) * f z + (2 - (α + β)) * f s := by ring
    rw [hsum] at key
    linarith

private lemma half' (f : ℝ → ℝ) (hf : ConvexOn ℝ Set.univ f) (x y z : ℝ)
    (hxz : z ≤ x) (hyz : z ≤ y) (h1 : x + z ≤ 2 * y) (h2 : y + z ≤ 2 * x) :
    2 * (f ((x + y) / 2) + f ((y + z) / 2) + f ((z + x) / 2)) ≤
      f x + f y + f z + 3 * f ((x + y + z) / 3) := by
  have hg : ConvexOn ℝ Set.univ (fun t => f (-t)) := by
    refine ⟨convex_univ, fun a _ b _ μ ν hμ hν hμν => ?_⟩
    have := hf.2 (Set.mem_univ (-a)) (Set.mem_univ (-b)) hμ hν hμν
    simp only [smul_eq_mul] at this ⊢
    rw [show -(μ * a + ν * b) = μ * -a + ν * -b by ring]
    exact this
  have := half (fun t => f (-t)) hg (-x) (-y) (-z) (by linarith) (by linarith) (by linarith)
    (by linarith)
  simp only [neg_neg] at this
  rw [show -((-x + -y) / 2) = (x + y) / 2 by ring, show -((-y + -z) / 2) = (y + z) / 2 by ring,
    show -((-z + -x) / 2) = (z + x) / 2 by ring,
    show -((-x + -y + -z) / 3) = (x + y + z) / 3 by ring] at this
  exact this

theorem solution (f : ℝ → ℝ) (hf : ConvexOn ℝ Set.univ f) (x y z : ℝ) :
    2 * (f ((x + y) / 2) + f ((y + z) / 2) + f ((z + x) / 2)) ≤
      f x + f y + f z + 3 * f ((x + y + z) / 3) := by
  rcases le_total x y with h1 | h1 <;> rcases le_total y z with h2 | h2 <;>
    rcases le_total x z with h3 | h3 <;>
    rcases le_total (2 * x) (y + z) with h4 | h4 <;>
    rcases le_total (2 * y) (x + z) with h5 | h5 <;>
    rcases le_total (2 * z) (x + y) with h6 | h6 <;>
    first
    | exact half f hf x y z (by linarith) (by linarith) (by linarith) (by linarith)
    | exact half' f hf x y z (by linarith) (by linarith) (by linarith) (by linarith)
    | (have := half f hf x z y (by linarith) (by linarith) (by linarith) (by linarith)
       simp only [add_comm, add_left_comm, add_assoc] at this ⊢; linarith)
    | (have := half' f hf x z y (by linarith) (by linarith) (by linarith) (by linarith)
       simp only [add_comm, add_left_comm, add_assoc] at this ⊢; linarith)
    | (have := half f hf y z x (by linarith) (by linarith) (by linarith) (by linarith)
       simp only [add_comm, add_left_comm, add_assoc] at this ⊢; linarith)
    | (have := half' f hf y z x (by linarith) (by linarith) (by linarith) (by linarith)
       simp only [add_comm, add_left_comm, add_assoc] at this ⊢; linarith)
