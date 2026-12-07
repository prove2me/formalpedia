-- Prove2me | solution 1 for KikuchiMoore.Moore.lemma_3_5
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T12:31:51.255606+00:00
-- url     : https://prove2.me/submissions/6cdcdd20-7210-4d6b-9edc-7665750448cb

import Definitions.hex_06.hex_bf.Def_KikuchiMoore_Moore_Operators

set_option autoImplicit false
open scoped BigOperators

namespace KM35
open KikuchiMoore.Moore

theorem cs_pair {X : Type*} [Fintype X] (T : Matrix X X ℝ) (g : X → ℝ) (u v : X → ℝ)
    (κ m : ℝ) (hT : ∀ x y, 0 ≤ T x y) (hg : ∀ x, m ≤ g x) (hm : 0 < m)
    (hrow : ∀ x, ∑ y, T x y ≤ g x) (hin : ∀ x, ∑ y, T y x ≤ κ) (hκ : 0 ≤ κ) :
    ∑ x, ∑ y, T x y * u x * v y / Real.sqrt (g x * g y)
      ≤ Real.sqrt (κ / m) * (Real.sqrt (∑ x, u x ^ 2) * Real.sqrt (∑ x, v x ^ 2)) := by
  have hgpos : ∀ x, 0 < g x := fun x => lt_of_lt_of_le hm (hg x)
  let f : X × X → ℝ := fun p => Real.sqrt (T p.1 p.2) * u p.1 / Real.sqrt (g p.1)
  let h : X × X → ℝ := fun p => Real.sqrt (T p.1 p.2) * v p.2 / Real.sqrt (g p.2)
  have hfh : ∀ p : X × X, f p * h p
      = T p.1 p.2 * u p.1 * v p.2 / Real.sqrt (g p.1 * g p.2) := by
    intro p
    simp only [f, h]
    rw [div_mul_div_comm, Real.sqrt_mul (hgpos _).le]
    congr 1
    calc Real.sqrt (T p.1 p.2) * u p.1 * (Real.sqrt (T p.1 p.2) * v p.2)
        = (Real.sqrt (T p.1 p.2) * Real.sqrt (T p.1 p.2)) * u p.1 * v p.2 := by ring
      _ = T p.1 p.2 * u p.1 * v p.2 := by rw [Real.mul_self_sqrt (hT _ _)]
  have hf2 : ∀ p : X × X, f p ^ 2 = T p.1 p.2 * u p.1 ^ 2 / g p.1 := by
    intro p
    simp only [f]
    rw [div_pow, mul_pow, Real.sq_sqrt (hT _ _), Real.sq_sqrt (hgpos _).le]
  have hh2 : ∀ p : X × X, h p ^ 2 = T p.1 p.2 * v p.2 ^ 2 / g p.2 := by
    intro p
    simp only [h]
    rw [div_pow, mul_pow, Real.sq_sqrt (hT _ _), Real.sq_sqrt (hgpos _).le]
  have hLHS : ∑ x, ∑ y, T x y * u x * v y / Real.sqrt (g x * g y)
      = ∑ p : X × X, f p * h p := by
    rw [← Fintype.sum_prod_type' (fun x y => T x y * u x * v y / Real.sqrt (g x * g y))]
    exact Finset.sum_congr rfl (fun p _ => (hfh p).symm)
  have hF : ∑ p : X × X, f p ^ 2 ≤ ∑ x, u x ^ 2 := by
    simp_rw [hf2]
    rw [Fintype.sum_prod_type' (fun x y => T x y * u x ^ 2 / g x)]
    refine Finset.sum_le_sum (fun x _ => ?_)
    have e : ∑ y, T x y * u x ^ 2 / g x = u x ^ 2 * ((∑ y, T x y) / g x) := by
      rw [Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun y _ => by ring)
    rw [e]
    have : (∑ y, T x y) / g x ≤ 1 := div_le_one_of_le₀ (hrow x) (hgpos x).le
    nlinarith [sq_nonneg (u x)]
  have hH : ∑ p : X × X, h p ^ 2 ≤ κ / m * ∑ x, v x ^ 2 := by
    simp_rw [hh2]
    rw [Fintype.sum_prod_type' (fun x y => T x y * v y ^ 2 / g y), Finset.sum_comm,
      Finset.mul_sum]
    refine Finset.sum_le_sum (fun y _ => ?_)
    have e : ∑ x, T x y * v y ^ 2 / g y = v y ^ 2 * ((∑ x, T x y) / g y) := by
      rw [Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun x _ => by ring)
    rw [e]
    have h1 : (∑ x, T x y) / g y ≤ κ / g y :=
      div_le_div_of_nonneg_right (hin y) (hgpos y).le
    have h2 : κ / g y ≤ κ / m := div_le_div_of_nonneg_left hκ hm (hg y)
    nlinarith [sq_nonneg (v y)]
  rw [hLHS]
  refine le_trans (Real.sum_mul_le_sqrt_mul_sqrt _ f h) ?_
  have s1 : Real.sqrt (∑ p : X × X, f p ^ 2) ≤ Real.sqrt (∑ x, u x ^ 2) := Real.sqrt_le_sqrt hF
  have s2 : Real.sqrt (∑ p : X × X, h p ^ 2) ≤ Real.sqrt (κ / m) * Real.sqrt (∑ x, v x ^ 2) := by
    rw [← Real.sqrt_mul (div_nonneg hκ hm.le)]
    exact Real.sqrt_le_sqrt hH
  calc Real.sqrt (∑ p : X × X, f p ^ 2) * Real.sqrt (∑ p : X × X, h p ^ 2)
      ≤ Real.sqrt (∑ x, u x ^ 2) * (Real.sqrt (κ / m) * Real.sqrt (∑ x, v x ^ 2)) :=
        mul_le_mul s1 s2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by ring

theorem main {I X : Type*} [Fintype I] [Fintype X] [DecidableEq X]
    (A : Matrix I I ℝ) (row : X → I) (W T : Matrix X X ℝ) (κ : ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hmean : 0 < meanDegree A)
    (hT : ∀ x y, 0 ≤ T x y)
    (horient : ∀ x y, W x y = T x y + T y x)
    (hlift : ∀ x, (∑ y, W x y) ≤ degree A (row x))
    (hin : ∀ x, (∑ y, T y x) ≤ κ) (hκ : 0 ≤ κ) :
    opNorm (normalizedLift A row W) ≤ 2 * Real.sqrt (κ / meanDegree A) := by
  have hg : ∀ x, meanDegree A ≤ gamma A (row x) := by
    intro x
    have : 0 ≤ degree A (row x) := Finset.sum_nonneg (fun j _ => hA _ j)
    simp only [gamma]; linarith
  have hrow : ∀ x, ∑ y, T x y ≤ gamma A (row x) := by
    intro x
    have h1 : ∑ y, T x y ≤ ∑ y, W x y :=
      Finset.sum_le_sum (fun y _ => by rw [horient]; linarith [hT y x])
    simp only [gamma]; linarith [hlift x]
  have CS := fun u v => cs_pair T (fun x => gamma A (row x)) u v κ (meanDegree A) hT hg hmean
    hrow hin hκ
  set C := 2 * Real.sqrt (κ / meanDegree A) with hC
  have hbil : ∀ u v : X → ℝ, ∑ x, u x * Matrix.mulVec (normalizedLift A row W) v x
      ≤ C * (Real.sqrt (∑ x, u x ^ 2) * Real.sqrt (∑ x, v x ^ 2)) := by
    intro u v
    have e1 : ∑ x, u x * Matrix.mulVec (normalizedLift A row W) v x
        = ∑ x, ∑ y, (T x y * u x * v y / Real.sqrt (gamma A (row x) * gamma A (row y))
            + T y x * u x * v y / Real.sqrt (gamma A (row x) * gamma A (row y))) := by
      simp only [Matrix.mulVec, dotProduct, normalizedLift, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
      rw [horient]; ring
    have e2 : ∑ x, ∑ y, T y x * u x * v y / Real.sqrt (gamma A (row x) * gamma A (row y))
        = ∑ x, ∑ y, T x y * v x * u y / Real.sqrt (gamma A (row x) * gamma A (row y)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
      rw [mul_comm (gamma A (row y))]; ring
    rw [e1]
    simp_rw [Finset.sum_add_distrib]
    rw [e2]
    have a1 := CS u v
    have a2 := CS v u
    rw [hC]
    nlinarith [a1, a2]
  unfold opNorm
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
  set w := Matrix.toEuclideanCLM (n := X) (𝕜 := ℝ) (normalizedLift A row W) v with hwdef
  have hw : w.ofLp = Matrix.mulVec (normalizedLift A row W) v.ofLp := rfl
  have nrm : ∀ z : EuclideanSpace ℝ X, ‖z‖ = Real.sqrt (∑ x, z.ofLp x ^ 2) := by
    intro z
    rw [EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have key : ‖w‖ ^ 2 ≤ C * (‖w‖ * ‖v‖) := by
    have h := hbil w.ofLp v.ofLp
    rw [← hw] at h
    have : ‖w‖ ^ 2 = ∑ x, w.ofLp x * w.ofLp x := by
      rw [nrm, Real.sq_sqrt (Finset.sum_nonneg (fun x _ => sq_nonneg _))]
      simp [sq]
    rw [this, nrm w, nrm v]; exact h
  rcases (norm_nonneg w).eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · have hv := norm_nonneg v
    nlinarith

end KM35

open KikuchiMoore.Moore in
theorem solution {I X : Type*} [Fintype I] [Fintype X] [DecidableEq X]
    (A : Matrix I I ℝ) (row : X → I) (W T : Matrix X X ℝ) (κ : ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hmean : 0 < meanDegree A)
    (hT : ∀ x y, 0 ≤ T x y)
    (horient : ∀ x y, W x y = T x y + T y x)
    (hlift : ∀ x, (∑ y, W x y) ≤ degree A (row x))
    (hin : ∀ x, (∑ y, T y x) ≤ κ) (hκ : 0 ≤ κ) :
    opNorm (normalizedLift A row W) ≤ 2 * Real.sqrt (κ / meanDegree A) :=
  KM35.main A row W T κ hA hmean hT horient hlift hin hκ

#print axioms solution
