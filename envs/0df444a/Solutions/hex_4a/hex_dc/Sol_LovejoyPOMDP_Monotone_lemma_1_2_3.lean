-- Prove2me | solution 1 for LovejoyPOMDP.Monotone.lemma_1_2_3
-- status  : ACCEPTED   (prove)
-- author  : @vebis
-- created : 2026-10-21T06:06:47.177362+00:00
-- url     : https://prove2.me/submissions/c58bfea6-4d3a-4ff5-ac24-b84c61a994d9

import Mathlib
import Definitions.hex_1c.hex_0e.Def_LovejoyPOMDP_Monotone_Model

set_option autoImplicit false
open LovejoyPOMDP.Monotone

section lpm
variable {S O A : Type*} [Fintype S] [Fintype O] [Fintype A]

lemma lpm_predict_nonneg (M : POMDP S O A) {π : S → ℝ} (hπ : π ∈ stdSimplex ℝ S) (a : A) (j : S) :
    0 ≤ M.predict π a j := by
  unfold POMDP.predict
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hπ.1 i) ((M.P_row a i).1 j))

lemma lpm_sigma_nonneg (M : POMDP S O A) {π : S → ℝ} (hπ : π ∈ stdSimplex ℝ S) (a : A) (k : O) :
    0 ≤ M.sigma π a k := by
  unfold POMDP.sigma
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
    mul_nonneg (mul_nonneg (hπ.1 i) ((M.P_row a i).1 j)) (M.R_pos a j k).le))

lemma lpm_bayes_eq (M : POMDP S O A) (π : S → ℝ) (a : A) (k : O) (j : S) :
    M.bayes π a k j = M.predict π a j * M.R a j k / M.sigma π a k := by
  unfold POMDP.bayes POMDP.predict
  rw [Finset.sum_mul]

lemma lpm_two_pt (A B C D a b c d : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (c1 : B * a ≤ A * b) (c2 : D * c ≤ C * d) (c5 : A * d ≤ C * b) (c6 : D * a ≤ C * b)
    (c7 : B * c ≤ C * b) : 0 ≤ A * d + C * b - B * c - D * a := by
  by_cases hCb : C * b = 0
  · have h1 : A * d = 0 := le_antisymm (by linarith) (mul_nonneg hA hd)
    have h2 : D * a = 0 := le_antisymm (by linarith) (mul_nonneg hD ha)
    have h3 : B * c = 0 := le_antisymm (by linarith) (mul_nonneg hB hc)
    linarith
  · have hpos : 0 < C * b := lt_of_le_of_ne (mul_nonneg hC hb) (Ne.symm hCb)
    have key : (A * d + C * b - B * c - D * a) * (C * b) =
        (A * b - B * a) * (C * d) + (C * d - D * c) * (B * a) + (C * b - D * a) * (C * b - B * c) := by
      ring
    have hrhs : 0 ≤ (A * b - B * a) * (C * d) + (C * d - D * c) * (B * a) +
        (C * b - D * a) * (C * b - B * c) := by
      have := mul_nonneg (sub_nonneg.2 c1) (mul_nonneg hC hd)
      have := mul_nonneg (sub_nonneg.2 c2) (mul_nonneg hB ha)
      have := mul_nonneg (sub_nonneg.2 c6) (sub_nonneg.2 c7)
      linarith
    by_contra hneg
    push_neg at hneg
    have := mul_neg_of_neg_of_pos hneg hpos
    linarith

end lpm

theorem solution {S O A : Type*} [Fintype S] [Fintype O] [Fintype A]
    [LinearOrder S] [LinearOrder O] [LinearOrder A] [Nonempty S] [Nonempty O] [Nonempty A]
    (M : POMDP S O A)
    {π : S → ℝ} (hπ : π ∈ stdSimplex ℝ S) (k : O)
    (ha : ∀ a a' : A, a' ≤ a → MLRGE (M.predict π a) (M.predict π a'))
    (hb : ∀ a a' : A, a' ≤ a → ∀ j j' : S, j' ≤ j →
      M.R a' j k * M.R a j' k ≤ M.R a j k * M.R a' j' k) :
    ∀ a a' : A, a' ≤ a → MLRGE (M.bayes π a k) (M.bayes π a' k) := by
  intro a a' haa' j j' hjj'
  -- here MLRGE x y : ∀ i i', i' ≤ i → x i' * y i ≤ x i * y i'
  rw [lpm_bayes_eq, lpm_bayes_eq, lpm_bayes_eq, lpm_bayes_eq]
  rw [div_mul_div_comm, div_mul_div_comm]
  apply div_le_div_of_nonneg_right _ (mul_nonneg (lpm_sigma_nonneg M hπ a k) (lpm_sigma_nonneg M hπ a' k))
  have h1 := ha a a' haa' j j' hjj'
  have h2 := hb a a' haa' j j' hjj'
  have hw1 := lpm_predict_nonneg M hπ a j'
  have hw2 := lpm_predict_nonneg M hπ a' j
  have hw3 := lpm_predict_nonneg M hπ a j
  have hw4 := lpm_predict_nonneg M hπ a' j'
  have hr1 := (M.R_pos a j' k).le
  have hr2 := (M.R_pos a' j k).le
  have hr3 := (M.R_pos a j k).le
  have hr4 := (M.R_pos a' j' k).le
  calc M.predict π a j' * M.R a j' k * (M.predict π a' j * M.R a' j k)
      = (M.predict π a j' * M.predict π a' j) * (M.R a' j k * M.R a j' k) := by ring
    _ ≤ (M.predict π a j * M.predict π a' j') * (M.R a j k * M.R a' j' k) :=
        mul_le_mul h1 h2 (mul_nonneg hr2 hr1) (mul_nonneg hw3 hw4)
    _ = M.predict π a j * M.R a j k * (M.predict π a' j' * M.R a' j' k) := by ring
