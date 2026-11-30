-- Prove2me | solution 1 for ThreeSumFuture.conditional_witness_tensorization
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T12:42:38.57009+00:00
-- url     : https://prove2.me/submissions/ce0139b2-5022-4640-bc47-a6570d4d1b06

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

open scoped BigOperators
open Finset

noncomputable section

private def entropy {I : Type*} [Fintype I] (p : I → ℝ) : ℝ :=
  ∑ i, Real.negMulLog (p i)

private theorem entropy_scale {I : Type*} [Fintype I] (a : ℝ) (p : I → ℝ)
    (hp : ∑ i, p i = 1) :
    entropy (fun i => a * p i) = Real.negMulLog a + a * entropy p := by
  unfold entropy
  simp_rw [Real.negMulLog_mul]
  rw [sum_add_distrib, ← sum_mul, hp, one_mul, mul_sum]

private theorem entropy_rows {I J : Type*} [Fintype I] [Fintype J]
    (p : I → ℝ) (q : I → J → ℝ) (hq : ∀ i, ∑ j, q i j = 1) :
    (∑ i, entropy (fun j => p i * q i j)) =
      entropy p + ∑ i, p i * entropy (q i) := by
  simp_rw [entropy_scale _ _ (hq _)]
  exact sum_add_distrib

private theorem weighted_entropy {I J : Type*} [Fintype I] [Fintype J]
    (a : I → ℝ) (b : I → J → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i j, 0 ≤ b i j) (hbtotal : ∀ i, ∑ j, b i j = 1) :
    Real.negMulLog (∑ i, a i) + (∑ i, a i * entropy (b i)) ≤
      entropy (fun j => ∑ i, a i * b i j) := by
  let A := ∑ i, a i
  have hA : 0 ≤ A := sum_nonneg (fun i _ => ha i)
  by_cases hz : A = 0
  · have hall : ∀ i, a i = 0 := fun i =>
      (sum_eq_zero_iff_of_nonneg (fun i _ => ha i)).mp hz i (mem_univ i)
    simp [hall, entropy]
  have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hz)
  let w := fun i => a i / A
  have hw : ∀ i, 0 ≤ w i := fun i => div_nonneg (ha i) hA
  have hwt : ∑ i, w i = 1 := by
    dsimp [w]
    rw [← sum_div]
    exact div_self hz
  let mixture := fun j => ∑ i, w i * b i j
  have htotal : ∑ j, mixture j = 1 := by
    unfold mixture
    rw [sum_comm]
    simp_rw [← mul_sum, hbtotal, mul_one]
    exact hwt
  have hpoint (j : J) :=
    Real.concaveOn_negMulLog.le_map_sum
      (t := (univ : Finset I)) (w := w) (p := fun i => b i j)
      (fun i _ => hw i) hwt (fun i _ => hb i j)
  have hJensen : (∑ i, w i * entropy (b i)) ≤ entropy mixture := by
    have h := sum_le_sum (fun j (_ : j ∈ (univ : Finset J)) => hpoint j)
    simp only [smul_eq_mul] at h
    unfold entropy mixture
    simp only [mul_sum]
    rw [sum_comm]
    exact h
  have hAw (i : I) : A * w i = a i := by
    dsimp [w]
    field_simp
  have hrow (j : J) : (∑ i, a i * b i j) = A * mixture j := by
    unfold mixture
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [← mul_assoc, hAw]
  have hweighted : (∑ i, a i * entropy (b i)) = A * ∑ i, w i * entropy (b i) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [← mul_assoc, hAw]
  simp_rw [hrow]
  rw [entropy_scale A mixture htotal, hweighted]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hJensen hA)

private theorem mean_sum_rows {I J : Type*} [Fintype I] [Fintype J]
    (p : I → ℝ) (q : I → J → ℝ) (hq : ∀ i, ∑ j, q i j = 1)
    (a : I → ℝ) (b : I → J → ℝ) :
    (∑ i, ∑ j, (p i * q i j) * (a i + b i j)) =
      (∑ i, p i * a i) + ∑ i, p i * ∑ j, q i j * b i j := by
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  calc
    _ = p i * ((∑ j, q i j * a i) + ∑ j, q i j * b i j) := by
      rw [← sum_add_distrib, mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [← sum_mul, hq i, one_mul, mul_add]

theorem solution
    {I J A B : Type*} [Fintype I] [Fintype J] [Fintype A] [Fintype B]
    (γ : ℝ) (p : I → ℝ) (q : I → J → ℝ) (K : I → A → ℝ)
    (L : I → J → B → ℝ) (g : I → ℝ) (h : J → ℝ)
    (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i j, 0 ≤ q i j) (hqtotal : ∀ i, ∑ j, q i j = 1)
    (hK : ∀ i a, 0 ≤ K i a) (hKtotal : ∀ i, ∑ a, K i a = 1)
    (hL : ∀ i j b, 0 ≤ L i j b) (hLtotal : ∀ i j, ∑ b, L i j b = 1)
    (hbank₁ : γ * (∑ i, Real.negMulLog (p i)) ≤
      2 * ∑ a, Real.negMulLog (∑ i, p i * K i a))
    (hbank₂ : ∀ i, γ * (∑ j, Real.negMulLog (q i j)) ≤
      2 * ∑ b, Real.negMulLog (∑ j, q i j * L i j b))
    (hquery₁ : 0 ≤ (2 - γ) * (∑ i, Real.negMulLog (p i)) - (∑ i, p i * g i) +
      2 * ∑ i, p i * ∑ a, Real.negMulLog (K i a))
    (hquery₂ : ∀ i, 0 ≤ (2 - γ) * (∑ j, Real.negMulLog (q i j)) -
      (∑ j, q i j * h j) + 2 * ∑ j, q i j * ∑ b, Real.negMulLog (L i j b)) :
    let input := fun i j => p i * q i j
    let kernel := fun i j a b => K i a * L i j b
    let H := ∑ i, ∑ j, Real.negMulLog (input i j)
    let Hout := ∑ a, ∑ b, Real.negMulLog (∑ i, ∑ j, input i j * kernel i j a b)
    let G := ∑ i, ∑ j, input i j * (g i + h j)
    let C := ∑ i, ∑ j, input i j * ∑ a, ∑ b, Real.negMulLog (kernel i j a b)
    γ * H ≤ 2 * Hout ∧ 0 ≤ (2 - γ) * H - G + 2 * C := by
  let output₁ := fun a => ∑ i, p i * K i a
  let output₂ := fun i b => ∑ j, q i j * L i j b
  have ho₂ (i : I) (b : B) : 0 ≤ output₂ i b :=
    sum_nonneg (fun j _ => mul_nonneg (hq i j) (hL i j b))
  have hototal (i : I) : ∑ b, output₂ i b = 1 := by
    unfold output₂
    rw [sum_comm]
    simp_rw [← mul_sum, hLtotal, mul_one]
    exact hqtotal i
  have houtput (a : A) (b : B) :
      (∑ i, ∑ j, (p i * q i j) * (K i a * L i j b)) =
        ∑ i, (p i * K i a) * output₂ i b := by
    apply sum_congr rfl
    intro i _
    rw [show output₂ i b = ∑ j, q i j * L i j b from rfl, mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  have hmixture (a : A) :=
    weighted_entropy (fun i => p i * K i a) output₂
      (fun i => mul_nonneg (hp i) (hK i a)) ho₂ hototal
  have hsumOut :
      (∑ a, ∑ i, (p i * K i a) * entropy (output₂ i)) =
        ∑ i, p i * entropy (output₂ i) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← sum_mul, ← mul_sum, hKtotal i, mul_one]
  have hout :
      entropy output₁ + (∑ i, p i * entropy (output₂ i)) ≤
        ∑ a, entropy (fun b => ∑ i, ∑ j, (p i * q i j) * (K i a * L i j b)) := by
    have hs := sum_le_sum (fun a (_ : a ∈ (univ : Finset A)) => hmixture a)
    rw [sum_add_distrib, hsumOut] at hs
    simp_rw [houtput]
    exact hs
  have hjoint := entropy_rows p q hqtotal
  have hbank₁' : γ * entropy p ≤ 2 * entropy output₁ := hbank₁
  have hbank₂' : γ * (∑ i, p i * entropy (q i)) ≤ 2 * ∑ i, p i * entropy (output₂ i) := by
    rw [mul_sum, mul_sum]
    apply sum_le_sum
    intro i _
    calc
      _ = p i * (γ * entropy (q i)) := by ring
      _ ≤ p i * (2 * entropy (output₂ i)) :=
        mul_le_mul_of_nonneg_left (hbank₂ i) (hp i)
      _ = _ := by ring
  have hC (i : I) (j : J) :
      (∑ a, entropy (fun b => K i a * L i j b)) =
        entropy (K i) + entropy (L i j) := by
    rw [entropy_rows (K i) (fun _ : A => L i j) (fun _ => hLtotal i j)]
    rw [← sum_mul, hKtotal i, one_mul]
  have hmeanG := mean_sum_rows p q hqtotal g (fun _ j => h j)
  have hmeanC := mean_sum_rows p q hqtotal (fun i => entropy (K i))
    (fun i j => entropy (L i j))
  have hquery₁' : 0 ≤ (2 - γ) * entropy p - (∑ i, p i * g i) +
      2 * ∑ i, p i * entropy (K i) := hquery₁
  have hquery₂' : 0 ≤ (2 - γ) * (∑ i, p i * entropy (q i)) -
      (∑ i, p i * ∑ j, q i j * h j) +
      2 * ∑ i, p i * ∑ j, q i j * entropy (L i j) := by
    have hs : 0 ≤ ∑ i, p i * ((2 - γ) * entropy (q i) - (∑ j, q i j * h j) +
        2 * ∑ j, q i j * entropy (L i j)) :=
      sum_nonneg (fun i _ => mul_nonneg (hp i) (hquery₂ i))
    have distr (i : I) :
        p i * ((2 - γ) * entropy (q i) - (∑ j, q i j * h j) +
          2 * ∑ j, q i j * entropy (L i j)) =
        (2 - γ) * (p i * entropy (q i)) - p i * (∑ j, q i j * h j) +
          2 * (p i * ∑ j, q i j * entropy (L i j)) := by ring
    simp_rw [distr, sum_add_distrib, sum_sub_distrib, ← mul_sum] at hs
    exact hs
  constructor
  · change γ * (∑ i, entropy (fun j => p i * q i j)) ≤
        2 * ∑ a, entropy (fun b => ∑ i, ∑ j, (p i * q i j) * (K i a * L i j b))
    rw [hjoint, mul_add]
    linarith only [hbank₁', hbank₂', hout]
  · change 0 ≤ (2 - γ) * (∑ i, entropy (fun j => p i * q i j)) -
        (∑ i, ∑ j, (p i * q i j) * (g i + h j)) +
        2 * ∑ i, ∑ j, (p i * q i j) * ∑ a, entropy (fun b => K i a * L i j b)
    simp_rw [hC]
    rw [hjoint, hmeanG, hmeanC]
    linarith only [hquery₁', hquery₂']
