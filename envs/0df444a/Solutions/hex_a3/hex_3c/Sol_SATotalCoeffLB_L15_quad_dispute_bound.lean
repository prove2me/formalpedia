-- Prove2me | solution 1 for SATotalCoeffLB.L15.quad_dispute_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:36:21.431715+00:00
-- url     : https://prove2.me/submissions/977db414-cc06-4561-8d63-bdb0c098076c

import Mathlib

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SATotalCoeffLB.L15.LAaux

section Spec

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {A : Type} [Fintype A] [DecidableEq A]

def Anb (φ : A → G) (v : Fin 2 × Fin 2 × G) (a : A) : Fin 2 × Fin 2 × G :=
  if v.1 = 0 then (1, v.2.1, φ a * v.2.2) else (0, v.2.1, (φ a)⁻¹ * v.2.2)

def Bnb (φ : A → G) (v : Fin 2 × Fin 2 × G) (b : A) : Fin 2 × Fin 2 × G :=
  if v.2.1 = 0 then (v.1, 1, v.2.2 * φ b) else (v.1, 0, v.2.2 * (φ b)⁻¹)

lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

lemma fin2_one_ne_zero : (1 : Fin 2) ≠ 0 := by decide

@[simp] lemma Anb_zero (φ : A → G) (j : Fin 2) (g : G) (a : A) :
    Anb φ (0, j, g) a = (1, j, φ a * g) := by simp [Anb]
@[simp] lemma Anb_one (φ : A → G) (j : Fin 2) (g : G) (a : A) :
    Anb φ (1, j, g) a = (0, j, (φ a)⁻¹ * g) := by simp [Anb, fin2_one_ne_zero]
@[simp] lemma Bnb_zero (φ : A → G) (i : Fin 2) (g : G) (b : A) :
    Bnb φ (i, 0, g) b = (i, 1, g * φ b) := by simp [Bnb]
@[simp] lemma Bnb_one (φ : A → G) (i : Fin 2) (g : G) (b : A) :
    Bnb φ (i, 1, g) b = (i, 0, g * (φ b)⁻¹) := by simp [Bnb, fin2_one_ne_zero]

lemma Anb_invol (φ : A → G) (a : A) : Function.Involutive (fun v => Anb φ v a) := by
  rintro ⟨i, j, g⟩; rcases fin2_cases i with rfl | rfl <;> simp

lemma Bnb_invol (φ : A → G) (b : A) : Function.Involutive (fun v => Bnb φ v b) := by
  rintro ⟨i, j, g⟩; rcases fin2_cases j with rfl | rfl <;> simp

lemma Bnb_Anb (φ : A → G) (v : Fin 2 × Fin 2 × G) (a b : A) :
    Bnb φ (Anb φ v a) b = Anb φ (Bnb φ v b) a := by
  obtain ⟨i, j, g⟩ := v
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> simp [mul_assoc]

lemma sum_V (F : Fin 2 × Fin 2 × G → ℝ) :
    ∑ v, F v = (∑ j, ∑ g, F (0, j, g)) + ∑ j, ∑ g, F (1, j, g) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Fintype.sum_prod_type]

lemma sum_V' (F : Fin 2 × Fin 2 × G → ℝ) :
    ∑ v, F v = (∑ i, ∑ g, F (i, 0, g)) + ∑ i, ∑ g, F (i, 1, g) := by
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]

lemma sqrt_mul_sqrt_le' (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : √x * √y ≤ (x + y) / 2 := by
  nlinarith [sq_nonneg (√x - √y), Real.sq_sqrt hx, Real.sq_sqrt hy]

lemma bilin (τ : A → G ≃ G) (lam : ℝ) (hlam : 0 ≤ lam)
    (hτ : ∀ u v : G → ℝ, ∑ g, u g = 0 → ∑ g, v g = 0 →
      |∑ g, ∑ a, u g * v (τ a g)| ≤
        lam * Fintype.card A * √(∑ g, u g ^ 2) * √(∑ g, v g ^ 2))
    (u v : G → ℝ) :
    ∑ g, ∑ a, u g * v (τ a g) ≤
      (Fintype.card A : ℝ) * (∑ g, u g) * (∑ g, v g) / Fintype.card G +
        lam * Fintype.card A * ((∑ g, u g ^ 2) + (∑ g, v g ^ 2)) / 2 := by
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  set N : ℝ := (Fintype.card G : ℝ) with hNdef
  set D : ℝ := (Fintype.card A : ℝ) with hDdef
  set μ := (∑ g, u g) / N with hμ
  set ν := (∑ g, v g) / N with hν
  have hsu : ∑ g, u g = N * μ := by rw [hμ]; field_simp
  have hsv : ∑ g, v g = N * ν := by rw [hν]; field_simp
  have hu0 : ∑ g, (u g - μ) = 0 := by
    rw [Finset.sum_sub_distrib, hsu]; simp [N]
  have hv0 : ∑ g, (v g - ν) = 0 := by
    rw [Finset.sum_sub_distrib, hsv]; simp [N]
  have hsq : ∀ (w : G → ℝ) (m : ℝ), ∑ g, w g = N * m →
      ∑ g, (w g - m) ^ 2 ≤ ∑ g, w g ^ 2 := by
    intro w m hw
    have : ∑ g, (w g - m) ^ 2 = ∑ g, w g ^ 2 - 2 * m * ∑ g, w g + N * m ^ 2 := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]
      ring_nf
      simp [Finset.mul_sum, Finset.sum_mul, mul_comm, mul_left_comm, mul_assoc]
    rw [this, hw]; nlinarith [sq_nonneg m]
  have hτsum : ∀ a, ∑ g, v (τ a g) = ∑ g, v g := fun a => (τ a).sum_comp v
  have hexp : ∑ g, ∑ a, u g * v (τ a g) =
      (∑ g, ∑ a, (u g - μ) * (v (τ a g) - ν)) + D * N * μ * ν := by
    have h1 : ∑ g, ∑ a, (u g - μ) * (v (τ a g) - ν) =
        (∑ g, ∑ a, u g * v (τ a g)) - ν * D * (∑ g, u g) - μ * (∑ a, ∑ g, v (τ a g))
          + N * D * μ * ν := by
      simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
      rw [Finset.sum_comm (f := fun g a => μ * v (τ a g))]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
        ← Finset.sum_mul, D, N]
      ring
    have h2 : ∑ a, ∑ g, v (τ a g) = D * ∑ g, v g := by
      simp only [hτsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, D]
    rw [h1, h2, hsu, hsv]; ring
  have hbd := hτ (fun g => u g - μ) (fun g => v g - ν) hu0 hv0
  have hA := hsq u μ hsu
  have hB := hsq v ν hsv
  have hs := sqrt_mul_sqrt_le' (∑ g, (u g - μ) ^ 2) (∑ g, (v g - ν) ^ 2)
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hD : 0 ≤ D := by positivity
  have hY : ∑ g, ∑ a, (u g - μ) * (v (τ a g) - ν) ≤
      lam * D * ((∑ g, u g ^ 2) + (∑ g, v g ^ 2)) / 2 := by
    have := (le_abs_self _).trans hbd
    have hlD : 0 ≤ lam * D := mul_nonneg hlam hD
    calc _ ≤ lam * D * (√(∑ g, (u g - μ) ^ 2) * √(∑ g, (v g - ν) ^ 2)) := by
          simpa [mul_assoc] using this
      _ ≤ lam * D * ((∑ g, (u g - μ) ^ 2 + ∑ g, (v g - ν) ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left hs hlD
      _ ≤ _ := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left (by linarith) hlD
  rw [hexp]
  have : D * N * μ * ν = D * (∑ g, u g) * (∑ g, v g) / N := by
    rw [hsu, hsv]; field_simp
  rw [this]; linarith

lemma sumA (φ : A → G) (f : Fin 2 × Fin 2 × G → ℝ) :
    ∑ v, f v * ∑ a, f (Anb φ v a) =
      2 * ∑ j, ∑ g, ∑ a, f (0, j, g) * f (1, j, φ a * g) := by
  rw [sum_V, two_mul]
  simp only [Anb_zero, Anb_one, Finset.mul_sum]
  have h : ∀ j : Fin 2, ∑ h, ∑ a, f (1, j, h) * f (0, j, (φ a)⁻¹ * h) =
      ∑ g, ∑ a, f (0, j, g) * f (1, j, φ a * g) := by
    intro j
    rw [Finset.sum_comm, Finset.sum_comm (f := fun g a => f (0, j, g) * f (1, j, φ a * g))]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Equiv.sum_comp (Equiv.mulLeft (φ a)) (fun h => f (1, j, h) * f (0, j, (φ a)⁻¹ * h))]
    simp [mul_comm]
  congr 1; exact Finset.sum_congr rfl (fun j _ => h j)

lemma sumB (φ : A → G) (f : Fin 2 × Fin 2 × G → ℝ) :
    ∑ v, f v * ∑ b, f (Bnb φ v b) =
      2 * ∑ i, ∑ g, ∑ b, f (i, 0, g) * f (i, 1, g * φ b) := by
  rw [sum_V', two_mul]
  simp only [Bnb_zero, Bnb_one, Finset.mul_sum]
  have h : ∀ i : Fin 2, ∑ h, ∑ b, f (i, 1, h) * f (i, 0, h * (φ b)⁻¹) =
      ∑ g, ∑ b, f (i, 0, g) * f (i, 1, g * φ b) := by
    intro i
    rw [Finset.sum_comm, Finset.sum_comm (f := fun g b => f (i, 0, g) * f (i, 1, g * φ b))]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [← Equiv.sum_comp (Equiv.mulRight (φ b)) (fun h => f (i, 1, h) * f (i, 0, h * (φ b)⁻¹))]
    simp [mul_comm]
  congr 1; exact Finset.sum_congr rfl (fun i _ => h i)

lemma bilinL (φ : A → G) (lam : ℝ) (hlam : 0 ≤ lam)
    (hL : ∀ u v : G → ℝ, ∑ g, u g = 0 → ∑ g, v g = 0 →
      |∑ g, ∑ a, u g * v (φ a * g)| ≤
        lam * Fintype.card A * √(∑ g, u g ^ 2) * √(∑ g, v g ^ 2))
    (u v : G → ℝ) :
    ∑ g, ∑ a, u g * v (φ a * g) ≤
      (Fintype.card A : ℝ) * (∑ g, u g) * (∑ g, v g) / Fintype.card G +
        lam * Fintype.card A * ((∑ g, u g ^ 2) + (∑ g, v g ^ 2)) / 2 :=
  bilin (fun a => Equiv.mulLeft (φ a)) lam hlam (fun u v hu hv => by simpa using hL u v hu hv) u v

lemma bilinR (φ : A → G) (lam : ℝ) (hlam : 0 ≤ lam)
    (hR : ∀ u v : G → ℝ, ∑ g, u g = 0 → ∑ g, v g = 0 →
      |∑ g, ∑ a, u g * v (g * φ a)| ≤
        lam * Fintype.card A * √(∑ g, u g ^ 2) * √(∑ g, v g ^ 2))
    (u v : G → ℝ) :
    ∑ g, ∑ a, u g * v (g * φ a) ≤
      (Fintype.card A : ℝ) * (∑ g, u g) * (∑ g, v g) / Fintype.card G +
        lam * Fintype.card A * ((∑ g, u g ^ 2) + (∑ g, v g ^ 2)) / 2 :=
  bilin (fun a => Equiv.mulRight (φ a)) lam hlam (fun u v hu hv => by simpa using hR u v hu hv) u v

lemma vertex_bound (φ : A → G) (lam : ℝ) (hlam : 0 ≤ lam)
    (hL : ∀ u v : G → ℝ, ∑ g, u g = 0 → ∑ g, v g = 0 →
      |∑ g, ∑ a, u g * v (φ a * g)| ≤
        lam * Fintype.card A * √(∑ g, u g ^ 2) * √(∑ g, v g ^ 2))
    (hR : ∀ u v : G → ℝ, ∑ g, u g = 0 → ∑ g, v g = 0 →
      |∑ g, ∑ a, u g * v (g * φ a)| ≤
        lam * Fintype.card A * √(∑ g, u g ^ 2) * √(∑ g, v g ^ 2))
    (f : Fin 2 × Fin 2 × G → ℝ) :
    ∑ v, f v * ((∑ a, f (Anb φ v a)) + ∑ b, f (Bnb φ v b)) ≤
      2 * Fintype.card A * ((∑ v, f v) ^ 2 / (4 * Fintype.card G) + lam * ∑ v, f v ^ 2) := by
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hD : (0 : ℝ) ≤ Fintype.card A := by positivity
  simp only [mul_add, Finset.sum_add_distrib]
  rw [sumA, sumB, sum_V (fun v => f v), sum_V (fun v => f v ^ 2)]
  simp only [Fin.sum_univ_two]
  have a0 := bilinL φ lam hlam hL (fun g => f (0, 0, g)) (fun g => f (1, 0, g))
  have a1 := bilinL φ lam hlam hL (fun g => f (0, 1, g)) (fun g => f (1, 1, g))
  have b0 := bilinR φ lam hlam hR (fun g => f (0, 0, g)) (fun g => f (0, 1, g))
  have b1 := bilinR φ lam hlam hR (fun g => f (1, 0, g)) (fun g => f (1, 1, g))
  set N : ℝ := (Fintype.card G : ℝ)
  set D : ℝ := (Fintype.card A : ℝ)
  set s00 := ∑ g, f (0, 0, g)
  set s01 := ∑ g, f (0, 1, g)
  set s10 := ∑ g, f (1, 0, g)
  set s11 := ∑ g, f (1, 1, g)
  set q00 := ∑ g, f (0, 0, g) ^ 2
  set q01 := ∑ g, f (0, 1, g) ^ 2
  set q10 := ∑ g, f (1, 0, g) ^ 2
  set q11 := ∑ g, f (1, 1, g) ^ 2
  have key : D * (s00 * s10 + s01 * s11 + s00 * s01 + s10 * s11) / N ≤
      D * ((s00 + s01 + s10 + s11) ^ 2 / 4) / N := by
    apply div_le_div_of_nonneg_right _ hN.le
    apply mul_le_mul_of_nonneg_left _ hD
    nlinarith [sq_nonneg (s00 + s11 - s01 - s10)]
  have e1 : D * s00 * s10 / N + D * s01 * s11 / N + D * s00 * s01 / N + D * s10 * s11 / N =
      D * (s00 * s10 + s01 * s11 + s00 * s01 + s10 * s11) / N := by ring
  have e2 : 2 * D * ((s00 + s01 + (s10 + s11)) ^ 2 / (4 * N)) =
      2 * (D * ((s00 + s01 + s10 + s11) ^ 2 / 4) / N) := by field_simp; ring
  nlinarith [key, e1, e2]

lemma vertexB_bound (φ : A → G) (lam : ℝ) (hlam : 0 ≤ lam)
    (hR : ∀ u v : G → ℝ, ∑ g, u g = 0 → ∑ g, v g = 0 →
      |∑ g, ∑ a, u g * v (g * φ a)| ≤
        lam * Fintype.card A * √(∑ g, u g ^ 2) * √(∑ g, v g ^ 2))
    (f : Fin 2 × Fin 2 × G → ℝ) (hf : ∀ v, 0 ≤ f v) :
    ∑ v, f v * ∑ b, f (Bnb φ v b) ≤
      Fintype.card A * ((∑ v, f v) ^ 2 / (2 * Fintype.card G)) +
        lam * Fintype.card A * ∑ v, f v ^ 2 := by
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hD : (0 : ℝ) ≤ Fintype.card A := by positivity
  rw [sumB, sum_V (fun v => f v), sum_V (fun v => f v ^ 2)]
  simp only [Fin.sum_univ_two]
  have b0 := bilinR φ lam hlam hR (fun g => f (0, 0, g)) (fun g => f (0, 1, g))
  have b1 := bilinR φ lam hlam hR (fun g => f (1, 0, g)) (fun g => f (1, 1, g))
  set N : ℝ := (Fintype.card G : ℝ)
  set D : ℝ := (Fintype.card A : ℝ)
  have p00 : 0 ≤ ∑ g, f (0, 0, g) := Finset.sum_nonneg (fun _ _ => hf _)
  have p01 : 0 ≤ ∑ g, f (0, 1, g) := Finset.sum_nonneg (fun _ _ => hf _)
  have p10 : 0 ≤ ∑ g, f (1, 0, g) := Finset.sum_nonneg (fun _ _ => hf _)
  have p11 : 0 ≤ ∑ g, f (1, 1, g) := Finset.sum_nonneg (fun _ _ => hf _)
  set s00 := ∑ g, f (0, 0, g)
  set s01 := ∑ g, f (0, 1, g)
  set s10 := ∑ g, f (1, 0, g)
  set s11 := ∑ g, f (1, 1, g)
  have key : 2 * (D * (s00 * s01 + s10 * s11) / N) ≤
      D * ((s00 + s01 + s10 + s11) ^ 2 / 2) / N := by
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hN.le
    have : 4 * (s00 * s01 + s10 * s11) ≤ (s00 + s01 + s10 + s11) ^ 2 := by
      nlinarith [sq_nonneg (s00 - s01), sq_nonneg (s10 - s11), mul_nonneg (add_nonneg p00 p01) (add_nonneg p10 p11)]
    nlinarith
  have e1 : D * s00 * s01 / N + D * s10 * s11 / N = D * (s00 * s01 + s10 * s11) / N := by ring
  have e2 : D * ((s00 + s01 + (s10 + s11)) ^ 2 / (2 * N)) =
      D * ((s00 + s01 + s10 + s11) ^ 2 / 2) / N := by field_simp; ring
  nlinarith [key, e1, e2]

lemma vertexA_bound (φ : A → G) (lam : ℝ) (hlam : 0 ≤ lam)
    (hL : ∀ u v : G → ℝ, ∑ g, u g = 0 → ∑ g, v g = 0 →
      |∑ g, ∑ a, u g * v (φ a * g)| ≤
        lam * Fintype.card A * √(∑ g, u g ^ 2) * √(∑ g, v g ^ 2))
    (f : Fin 2 × Fin 2 × G → ℝ) (hf : ∀ v, 0 ≤ f v) :
    ∑ v, f v * ∑ a, f (Anb φ v a) ≤
      Fintype.card A * ((∑ v, f v) ^ 2 / (2 * Fintype.card G)) +
        lam * Fintype.card A * ∑ v, f v ^ 2 := by
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hD : (0 : ℝ) ≤ Fintype.card A := by positivity
  rw [sumA, sum_V (fun v => f v), sum_V (fun v => f v ^ 2)]
  simp only [Fin.sum_univ_two]
  have a0 := bilinL φ lam hlam hL (fun g => f (0, 0, g)) (fun g => f (1, 0, g))
  have a1 := bilinL φ lam hlam hL (fun g => f (0, 1, g)) (fun g => f (1, 1, g))
  set N : ℝ := (Fintype.card G : ℝ)
  set D : ℝ := (Fintype.card A : ℝ)
  have p00 : 0 ≤ ∑ g, f (0, 0, g) := Finset.sum_nonneg (fun _ _ => hf _)
  have p01 : 0 ≤ ∑ g, f (0, 1, g) := Finset.sum_nonneg (fun _ _ => hf _)
  have p10 : 0 ≤ ∑ g, f (1, 0, g) := Finset.sum_nonneg (fun _ _ => hf _)
  have p11 : 0 ≤ ∑ g, f (1, 1, g) := Finset.sum_nonneg (fun _ _ => hf _)
  set s00 := ∑ g, f (0, 0, g)
  set s01 := ∑ g, f (0, 1, g)
  set s10 := ∑ g, f (1, 0, g)
  set s11 := ∑ g, f (1, 1, g)
  have key : 2 * (D * (s00 * s10 + s01 * s11) / N) ≤
      D * ((s00 + s01 + s10 + s11) ^ 2 / 2) / N := by
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hN.le
    have : 4 * (s00 * s10 + s01 * s11) ≤ (s00 + s01 + s10 + s11) ^ 2 := by
      nlinarith [sq_nonneg (s00 - s10), sq_nonneg (s01 - s11), mul_nonneg (add_nonneg p00 p10) (add_nonneg p01 p11)]
    nlinarith
  have e1 : D * s00 * s10 / N + D * s01 * s11 / N = D * (s00 * s10 + s01 * s11) / N := by ring
  have e2 : D * ((s00 + s01 + (s10 + s11)) ^ 2 / (2 * N)) =
      D * ((s00 + s01 + s10 + s11) ^ 2 / 2) / N := by field_simp; ring
  nlinarith [key, e1, e2]

end Spec

end SATotalCoeffLB.L15.LAaux


open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SATotalCoeffLB.L15.LAaux

section Comb

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {A : Type} [Fintype A] [DecidableEq A]
  (φ : A → G) (W : Fin 2 → Fin 2 → G → A → A → ZMod 2)

abbrev Wv (v : Fin 2 × Fin 2 × G) : A → A → ZMod 2 := W v.1 v.2.1 v.2.2

abbrev dA (v : Fin 2 × Fin 2 × G) (a : A) : Prop := Wv W v a ≠ Wv W (Anb φ v a) a

abbrev dB (v : Fin 2 × Fin 2 × G) (b : A) : Prop :=
  (fun a => Wv W v a b) ≠ (fun a => Wv W (Bnb φ v b) a b)

noncomputable def nA (v : Fin 2 × Fin 2 × G) : ℝ := ∑ a, if dA φ W v a then 1 else 0
noncomputable def nB (v : Fin 2 × Fin 2 × G) : ℝ := ∑ b, if dB φ W v b then 1 else 0
noncomputable def PA (v : Fin 2 × Fin 2 × G) (a : A) : ℝ :=
  ∑ b, if dA φ W (Bnb φ v b) a then 1 else 0
noncomputable def PB (v : Fin 2 × Fin 2 × G) (b : A) : ℝ :=
  ∑ a, if dB φ W (Anb φ v a) b then 1 else 0

lemma Anb_Anb (v : Fin 2 × Fin 2 × G) (a : A) : Anb φ (Anb φ v a) a = v := Anb_invol φ a v

lemma Bnb_Bnb (v : Fin 2 × Fin 2 × G) (b : A) : Bnb φ (Bnb φ v b) b = v := Bnb_invol φ b v

lemma dA_symm (v : Fin 2 × Fin 2 × G) (a : A) : dA φ W (Anb φ v a) a ↔ dA φ W v a := by
  simp only [dA, Anb_Anb]; exact ne_comm

lemma dB_symm (v : Fin 2 × Fin 2 × G) (b : A) : dB φ W (Bnb φ v b) b ↔ dB φ W v b := by
  simp only [dB, Bnb_Bnb]; exact ne_comm

lemma ind_nonneg (P : Prop) [Decidable P] : (0 : ℝ) ≤ if P then 1 else 0 := by
  split_ifs <;> norm_num

lemma ind_le_one (P : Prop) [Decidable P] : (if P then (1 : ℝ) else 0) ≤ 1 := by
  split_ifs <;> norm_num

lemma ind_le3 (P Q1 Q2 Q3 : Prop) [Decidable P] [Decidable Q1] [Decidable Q2] [Decidable Q3]
    (h : P → Q1 ∨ Q2 ∨ Q3) :
    (if P then (1 : ℝ) else 0) ≤
      (if Q1 then 1 else 0) + (if Q2 then 1 else 0) + (if Q3 then 1 else 0) := by
  have := ind_nonneg Q1; have := ind_nonneg Q2; have := ind_nonneg Q3
  by_cases hP : P
  · rw [if_pos hP]
    rcases h hP with k | k | k
    · rw [if_pos k]; linarith
    · rw [if_pos k]; linarith
    · rw [if_pos k]; linarith
  · rw [if_neg hP]; linarith

lemma ind_le2 (P Q1 Q2 : Prop) [Decidable P] [Decidable Q1] [Decidable Q2]
    (h : P → Q1 ∨ Q2) :
    (if P then (1 : ℝ) else 0) ≤ (if Q1 then 1 else 0) + (if Q2 then 1 else 0) := by
  have := ind_nonneg Q1; have := ind_nonneg Q2
  by_cases hP : P
  · rw [if_pos hP]
    rcases h hP with k | k
    · rw [if_pos k]; linarith
    · rw [if_pos k]; linarith
  · rw [if_neg hP]; linarith

lemma nA_nonneg (v : Fin 2 × Fin 2 × G) : 0 ≤ nA φ W v :=
  Finset.sum_nonneg (fun _ _ => ind_nonneg _)
lemma nB_nonneg (v : Fin 2 × Fin 2 × G) : 0 ≤ nB φ W v :=
  Finset.sum_nonneg (fun _ _ => ind_nonneg _)
lemma nA_le (v : Fin 2 × Fin 2 × G) : nA φ W v ≤ Fintype.card A := by
  unfold nA
  calc _ ≤ ∑ _a : A, (1 : ℝ) := Finset.sum_le_sum (fun _ _ => ind_le_one _)
    _ = _ := by simp
lemma nB_le (v : Fin 2 × Fin 2 × G) : nB φ W v ≤ Fintype.card A := by
  unfold nB
  calc _ ≤ ∑ _a : A, (1 : ℝ) := Finset.sum_le_sum (fun _ _ => ind_le_one _)
    _ = _ := by simp

lemma card_filter_real {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    ((Finset.univ.filter p).card : ℝ) = ∑ x, if p x then 1 else 0 := by
  rw [Finset.card_filter]; push_cast; rfl

variable (C₀ : Submodule (ZMod 2) (A → ZMod 2))

lemma claim410A (hW : ∀ i j g, (∀ a, W i j g a ∈ C₀) ∧ ∀ b, (fun a => W i j g a b) ∈ C₀)
    (δ₀ : ℝ) (hd : ∀ z ∈ C₀, z ≠ 0 →
      δ₀ * Fintype.card A ≤ ((Finset.univ.filter fun a => z a ≠ 0).card : ℝ))
    (v : Fin 2 × Fin 2 × G) (a : A) (h : dA φ W v a) :
    δ₀ * Fintype.card A ≤ nB φ W v + nB φ W (Anb φ v a) + PA φ W v a := by
  have hz : Wv W v a - Wv W (Anb φ v a) a ∈ C₀ := C₀.sub_mem ((hW _ _ _).1 a) ((hW _ _ _).1 a)
  have hz0 : Wv W v a - Wv W (Anb φ v a) a ≠ 0 := sub_ne_zero.mpr h
  refine (hd _ hz hz0).trans ?_
  rw [card_filter_real]
  simp only [nB, PA, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro b _
  apply ind_le3
  intro hb
  by_contra hc; push_neg at hc; obtain ⟨c1, c2, c3⟩ := hc
  apply hb
  have e1 : Wv W v a b = Wv W (Bnb φ v b) a b := congrFun c1 a
  have e2 : Wv W (Anb φ v a) a b = Wv W (Bnb φ (Anb φ v a) b) a b := congrFun c2 a
  have e3 : Wv W (Bnb φ v b) a b = Wv W (Anb φ (Bnb φ v b) a) a b := congrFun c3 b
  rw [Bnb_Anb] at e2
  rw [Pi.sub_apply, e1, e3, ← e2, sub_self]

lemma claim410B (hW : ∀ i j g, (∀ a, W i j g a ∈ C₀) ∧ ∀ b, (fun a => W i j g a b) ∈ C₀)
    (δ₀ : ℝ) (hd : ∀ z ∈ C₀, z ≠ 0 →
      δ₀ * Fintype.card A ≤ ((Finset.univ.filter fun a => z a ≠ 0).card : ℝ))
    (v : Fin 2 × Fin 2 × G) (b : A) (h : dB φ W v b) :
    δ₀ * Fintype.card A ≤ nA φ W v + nA φ W (Bnb φ v b) + PB φ W v b := by
  have hz : (fun a => Wv W v a b) - (fun a => Wv W (Bnb φ v b) a b) ∈ C₀ :=
    C₀.sub_mem ((hW _ _ _).2 b) ((hW _ _ _).2 b)
  have hz0 : (fun a => Wv W v a b) - (fun a => Wv W (Bnb φ v b) a b) ≠ 0 := sub_ne_zero.mpr h
  refine (hd _ hz hz0).trans ?_
  rw [card_filter_real]
  simp only [nA, PB, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro a _
  apply ind_le3
  intro ha
  by_contra hc; push_neg at hc; obtain ⟨c1, c2, c3⟩ := hc
  apply ha
  have e1 : Wv W v a b = Wv W (Anb φ v a) a b := congrFun c1 b
  have e2 : Wv W (Bnb φ v b) a b = Wv W (Anb φ (Bnb φ v b) a) a b := congrFun c2 b
  have e3 : Wv W (Anb φ v a) a b = Wv W (Bnb φ (Anb φ v a) b) a b := congrFun c3 a
  rw [Bnb_Anb] at e3
  rw [Pi.sub_apply, e1, e3, ← e2, sub_self]

lemma reindexA (a : A) (F : Fin 2 × Fin 2 × G → ℝ) : ∑ v, F (Anb φ v a) = ∑ v, F v :=
  Equiv.sum_comp (Function.Involutive.toPerm _ (Anb_invol φ a)) F

lemma reindexB (b : A) (F : Fin 2 × Fin 2 × G → ℝ) : ∑ v, F (Bnb φ v b) = ∑ v, F v :=
  Equiv.sum_comp (Function.Involutive.toPerm _ (Bnb_invol φ b)) F

lemma sum410A (hW : ∀ i j g, (∀ a, W i j g a ∈ C₀) ∧ ∀ b, (fun a => W i j g a b) ∈ C₀)
    (δ₀ : ℝ) (hd : ∀ z ∈ C₀, z ≠ 0 →
      δ₀ * Fintype.card A ≤ ((Finset.univ.filter fun a => z a ≠ 0).card : ℝ)) :
    δ₀ * Fintype.card A * ∑ v, nA φ W v ≤
      2 * (∑ v, nA φ W v * nB φ W v) +
        ∑ v, ∑ a, (if dA φ W v a then (1 : ℝ) else 0) * PA φ W v a := by
  have hmid : ∑ v, ∑ a, (if dA φ W v a then (1 : ℝ) else 0) * nB φ W (Anb φ v a) =
      ∑ v, nA φ W v * nB φ W v := by
    rw [Finset.sum_comm]
    have : ∀ a, ∑ v, (if dA φ W v a then (1 : ℝ) else 0) * nB φ W (Anb φ v a) =
        ∑ v, (if dA φ W v a then (1 : ℝ) else 0) * nB φ W v := by
      intro a
      rw [← reindexA φ a (fun v => (if dA φ W v a then (1 : ℝ) else 0) * nB φ W (Anb φ v a))]
      simp only [Anb_Anb]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [if_congr (dA_symm φ W v a) rfl rfl]
    simp only [this]
    rw [Finset.sum_comm]
    simp only [nA, Finset.sum_mul]
  calc δ₀ * Fintype.card A * ∑ v, nA φ W v
      = ∑ v, ∑ a, (if dA φ W v a then (1 : ℝ) else 0) * (δ₀ * Fintype.card A) := by
        simp only [nA, Finset.mul_sum, Finset.sum_mul, mul_comm]
    _ ≤ ∑ v, ∑ a, (if dA φ W v a then (1 : ℝ) else 0) *
          (nB φ W v + nB φ W (Anb φ v a) + PA φ W v a) := by
        apply Finset.sum_le_sum; intro v _; apply Finset.sum_le_sum; intro a _
        by_cases h : dA φ W v a
        · rw [if_pos h, one_mul, one_mul]; exact claim410A φ W C₀ hW δ₀ hd v a h
        · rw [if_neg h, zero_mul, zero_mul]
    _ = (∑ v, nA φ W v * nB φ W v) +
          (∑ v, ∑ a, (if dA φ W v a then (1 : ℝ) else 0) * nB φ W (Anb φ v a)) +
          ∑ v, ∑ a, (if dA φ W v a then (1 : ℝ) else 0) * PA φ W v a := by
        simp only [mul_add, Finset.sum_add_distrib, nA, Finset.sum_mul]
    _ = _ := by rw [hmid]; ring

lemma sum410B (hW : ∀ i j g, (∀ a, W i j g a ∈ C₀) ∧ ∀ b, (fun a => W i j g a b) ∈ C₀)
    (δ₀ : ℝ) (hd : ∀ z ∈ C₀, z ≠ 0 →
      δ₀ * Fintype.card A ≤ ((Finset.univ.filter fun a => z a ≠ 0).card : ℝ)) :
    δ₀ * Fintype.card A * ∑ v, nB φ W v ≤
      2 * (∑ v, nA φ W v * nB φ W v) +
        ∑ v, ∑ b, (if dB φ W v b then (1 : ℝ) else 0) * PB φ W v b := by
  have hmid : ∑ v, ∑ b, (if dB φ W v b then (1 : ℝ) else 0) * nA φ W (Bnb φ v b) =
      ∑ v, nA φ W v * nB φ W v := by
    rw [Finset.sum_comm]
    have : ∀ b, ∑ v, (if dB φ W v b then (1 : ℝ) else 0) * nA φ W (Bnb φ v b) =
        ∑ v, (if dB φ W v b then (1 : ℝ) else 0) * nA φ W v := by
      intro b
      rw [← reindexB φ b (fun v => (if dB φ W v b then (1 : ℝ) else 0) * nA φ W (Bnb φ v b))]
      simp only [Bnb_Bnb]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [if_congr (dB_symm φ W v b) rfl rfl]
    simp only [this]
    rw [Finset.sum_comm]
    simp only [nB, Finset.sum_mul, Finset.mul_sum, mul_comm]
  calc δ₀ * Fintype.card A * ∑ v, nB φ W v
      = ∑ v, ∑ b, (if dB φ W v b then (1 : ℝ) else 0) * (δ₀ * Fintype.card A) := by
        simp only [nB, Finset.mul_sum, Finset.sum_mul, mul_comm]
    _ ≤ ∑ v, ∑ b, (if dB φ W v b then (1 : ℝ) else 0) *
          (nA φ W v + nA φ W (Bnb φ v b) + PB φ W v b) := by
        apply Finset.sum_le_sum; intro v _; apply Finset.sum_le_sum; intro b _
        by_cases h : dB φ W v b
        · rw [if_pos h, one_mul, one_mul]; exact claim410B φ W C₀ hW δ₀ hd v b h
        · rw [if_neg h, zero_mul, zero_mul]
    _ = (∑ v, nB φ W v * nA φ W v) +
          (∑ v, ∑ b, (if dB φ W v b then (1 : ℝ) else 0) * nA φ W (Bnb φ v b)) +
          ∑ v, ∑ b, (if dB φ W v b then (1 : ℝ) else 0) * PB φ W v b := by
        simp only [mul_add, Finset.sum_add_distrib, nB, Finset.sum_mul]
    _ = _ := by rw [hmid]; simp only [mul_comm (nB φ W _)]; ring

lemma claim411 (hW : ∀ i j g, (∀ a, W i j g a ∈ C₀) ∧ ∀ b, (fun a => W i j g a b) ∈ C₀)
    (κ₀ : ℝ) (hκ₀ : 0 < κ₀)
    (hagr : ∀ w₁ w₂ : A → A → ZMod 2, (∀ a, w₁ a ∈ C₀) → (∀ b, (fun a => w₂ a b) ∈ C₀) →
      ∃ w : A → A → ZMod 2, (∀ a, w a ∈ C₀) ∧ (∀ b, (fun a => w a b) ∈ C₀) ∧
        κ₀ * Fintype.card A * (((Finset.univ.filter fun a => w₁ a ≠ w a).card : ℝ) +
          ((Finset.univ.filter fun b => (fun a => w₂ a b) ≠ (fun a => w a b)).card : ℝ)) ≤
        ((Finset.univ.filter fun p : A × A => w₁ p.1 p.2 ≠ w₂ p.1 p.2).card : ℝ))
    (hopt : ∀ (i j : Fin 2) (g : G) (w : A → A → ZMod 2),
      (∀ a, w a ∈ C₀) → (∀ b, (fun a => w a b) ∈ C₀) →
      (Finset.univ.filter fun a =>
          W i j g a ≠ (if i = 0 then W 1 j (φ a * g) a else W 0 j ((φ a)⁻¹ * g) a)).card +
        (Finset.univ.filter fun b => (fun a => W i j g a b) ≠
          (if j = 0 then fun a => W i 1 (g * φ b) a b else fun a => W i 0 (g * (φ b)⁻¹) a b)).card ≤
      (Finset.univ.filter fun a =>
          w a ≠ (if i = 0 then W 1 j (φ a * g) a else W 0 j ((φ a)⁻¹ * g) a)).card +
        (Finset.univ.filter fun b => (fun a => w a b) ≠
          (if j = 0 then fun a => W i 1 (g * φ b) a b else fun a => W i 0 (g * (φ b)⁻¹) a b)).card)
    (v : Fin 2 × Fin 2 × G) :
    κ₀ * Fintype.card A * (nA φ W v + nB φ W v) ≤
      (∑ a, nB φ W (Anb φ v a)) + ∑ b, nA φ W (Bnb φ v b) := by
  obtain ⟨i, j, g⟩ := v
  have eA : ∀ a, (if i = 0 then W 1 j (φ a * g) a else W 0 j ((φ a)⁻¹ * g) a) =
      Wv W (Anb φ (i, j, g) a) a := by
    intro a; unfold Anb; split_ifs <;> rfl
  have eB : ∀ b, (if j = 0 then fun a => W i 1 (g * φ b) a b else fun a => W i 0 (g * (φ b)⁻¹) a b) =
      fun a => Wv W (Bnb φ (i, j, g) b) a b := by
    intro b; unfold Bnb; split_ifs <;> rfl
  set v : Fin 2 × Fin 2 × G := (i, j, g) with hv
  set w₁ : A → A → ZMod 2 := fun a => Wv W (Anb φ v a) a
  set w₂ : A → A → ZMod 2 := fun a b => Wv W (Bnb φ v b) a b
  obtain ⟨w, hw1, hw2, hκ⟩ := hagr w₁ w₂ (fun a => (hW _ _ _).1 a) (fun b => (hW _ _ _).2 b)
  have ho := hopt i j g w hw1 hw2
  simp only [eA, eB] at ho
  have ho' : nA φ W v + nB φ W v ≤
      ((Finset.univ.filter fun a => w₁ a ≠ w a).card : ℝ) +
        ((Finset.univ.filter fun b => (fun a => w₂ a b) ≠ (fun a => w a b)).card : ℝ) := by
    have h1 : nA φ W v + nB φ W v =
        (((Finset.univ.filter fun a => W i j g a ≠ Wv W (Anb φ v a) a).card +
          (Finset.univ.filter fun b => (fun a => W i j g a b) ≠
            fun a => Wv W (Bnb φ v b) a b).card : ℕ) : ℝ) := by
      push_cast; rw [card_filter_real, card_filter_real]; rfl
    have h2 : ((Finset.univ.filter fun a => w₁ a ≠ w a).card : ℝ) +
        ((Finset.univ.filter fun b => (fun a => w₂ a b) ≠ (fun a => w a b)).card : ℝ) =
        (((Finset.univ.filter fun a => w a ≠ Wv W (Anb φ v a) a).card +
          (Finset.univ.filter fun b => (fun a => w a b) ≠
            fun a => Wv W (Bnb φ v b) a b).card : ℕ) : ℝ) := by
      push_cast
      simp only [card_filter_real]
      congr 1 <;> exact Finset.sum_congr rfl (fun x _ => if_congr ne_comm rfl rfl)
    rw [h1, h2]; exact_mod_cast ho
  have hD : 0 ≤ κ₀ * (Fintype.card A : ℝ) := by positivity
  have hcount : ((Finset.univ.filter fun p : A × A => w₁ p.1 p.2 ≠ w₂ p.1 p.2).card : ℝ) ≤
      (∑ a, nB φ W (Anb φ v a)) + ∑ b, nA φ W (Bnb φ v b) := by
    rw [card_filter_real, Fintype.sum_prod_type]
    simp only [nA, nB]
    rw [Finset.sum_comm (f := fun b a => if dA φ W (Bnb φ v b) a then (1 : ℝ) else 0),
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro a _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro b _
    apply ind_le2
    intro hab
    by_contra hc; push_neg at hc; obtain ⟨c1, c2⟩ := hc
    apply hab
    have e1 : Wv W (Anb φ v a) a b = Wv W (Bnb φ (Anb φ v a) b) a b := congrFun c1 a
    have e2 : Wv W (Bnb φ v b) a b = Wv W (Anb φ (Bnb φ v b) a) a b := congrFun c2 b
    rw [Bnb_Anb] at e1
    show Wv W (Anb φ v a) a b = Wv W (Bnb φ v b) a b
    rw [e1, e2]
  calc κ₀ * Fintype.card A * (nA φ W v + nB φ W v)
      ≤ κ₀ * Fintype.card A * (((Finset.univ.filter fun a => w₁ a ≠ w a).card : ℝ) +
        ((Finset.univ.filter fun b => (fun a => w₂ a b) ≠ (fun a => w a b)).card : ℝ)) :=
        mul_le_mul_of_nonneg_left ho' hD
    _ ≤ _ := hκ
    _ ≤ _ := hcount

lemma sum_nA : ∑ v, nA φ W v = 2 * ((Finset.univ.filter fun p : Fin 2 × G × A =>
      W 0 p.1 p.2.1 p.2.2 ≠ W 1 p.1 (φ p.2.2 * p.2.1) p.2.2).card : ℝ) := by
  rw [card_filter_real, sum_V, two_mul]
  simp only [nA, dA, Wv, Anb_zero, Anb_one]
  rw [Fintype.sum_prod_type]; simp only [Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_comm, Finset.sum_comm (f := fun g a => if W 0 j g a ≠ W 1 j (φ a * g) a then (1:ℝ) else 0)]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← Equiv.sum_comp (Equiv.mulLeft (φ a))
    (fun h => if W 1 j h a ≠ W 0 j ((φ a)⁻¹ * h) a then (1:ℝ) else 0)]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  simp only [Equiv.coe_mulLeft, inv_mul_cancel_left]
  exact if_congr ne_comm rfl rfl

lemma sum_nB : ∑ v, nB φ W v = 2 * ((Finset.univ.filter fun p : Fin 2 × G × A =>
      (fun a => W p.1 0 p.2.1 a p.2.2) ≠ (fun a => W p.1 1 (p.2.1 * φ p.2.2) a p.2.2)).card : ℝ) := by
  rw [card_filter_real, sum_V', two_mul]
  simp only [nB, dB, Wv, Bnb_zero, Bnb_one]
  rw [Fintype.sum_prod_type]; simp only [Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm, Finset.sum_comm (f := fun g b =>
    if (fun a => W i 0 g a b) ≠ (fun a => W i 1 (g * φ b) a b) then (1:ℝ) else 0)]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [← Equiv.sum_comp (Equiv.mulRight (φ b))
    (fun h => if (fun a => W i 1 h a b) ≠ (fun a => W i 0 (h * (φ b)⁻¹) a b) then (1:ℝ) else 0)]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  simp only [Equiv.coe_mulRight, mul_inv_cancel_right]
  exact if_congr ne_comm rfl rfl

lemma sum_sq_le_sq_sum' {ι : Type} [Fintype ι] (m : ι → ℝ) (hm : ∀ i, 0 ≤ m i) :
    ∑ i, m i ^ 2 ≤ (∑ i, m i) ^ 2 := by
  have hle : ∀ i, m i ≤ ∑ j, m j := fun i =>
    Finset.single_le_sum (fun j _ => hm j) (Finset.mem_univ i)
  calc ∑ i, m i ^ 2 ≤ ∑ i, m i * ∑ j, m j := by
        apply Finset.sum_le_sum; intro i _
        rw [sq]; exact mul_le_mul_of_nonneg_left (hle i) (hm i)
    _ = _ := by rw [← Finset.sum_mul, sq]

lemma ind_sq (P : Prop) [Decidable P] : (if P then (1 : ℝ) else 0) ^ 2 = if P then 1 else 0 := by
  split_ifs <;> norm_num

lemma F4A (lam : ℝ) (hlam : 0 ≤ lam)
    (hR : ∀ u v : G → ℝ, ∑ g, u g = 0 → ∑ g, v g = 0 →
      |∑ g, ∑ a, u g * v (g * φ a)| ≤
        lam * Fintype.card A * √(∑ g, u g ^ 2) * √(∑ g, v g ^ 2)) :
    ∑ v, ∑ a, (if dA φ W v a then (1 : ℝ) else 0) * PA φ W v a ≤
      Fintype.card A * (∑ v, nA φ W v) ^ 2 / (2 * Fintype.card G) +
        lam * Fintype.card A * ∑ v, nA φ W v := by
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hD : (0 : ℝ) ≤ Fintype.card A := by positivity
  set m : A → ℝ := fun a => ∑ v, (if dA φ W v a then (1 : ℝ) else 0) with hm
  have hS : ∑ v, nA φ W v = ∑ a, m a := by
    simp only [nA, hm]; rw [Finset.sum_comm]
  have each : ∀ a, ∑ v, (if dA φ W v a then (1 : ℝ) else 0) *
      ∑ b, (if dA φ W (Bnb φ v b) a then (1 : ℝ) else 0) ≤
      Fintype.card A * (m a ^ 2 / (2 * Fintype.card G)) + lam * Fintype.card A * m a := by
    intro a
    have := vertexB_bound φ lam hlam hR (fun v => if dA φ W v a then (1 : ℝ) else 0)
      (fun v => ind_nonneg _)
    simp only [ind_sq] at this
    exact this
  calc ∑ v, ∑ a, (if dA φ W v a then (1 : ℝ) else 0) * PA φ W v a
      = ∑ a, ∑ v, (if dA φ W v a then (1 : ℝ) else 0) *
          ∑ b, (if dA φ W (Bnb φ v b) a then (1 : ℝ) else 0) := by
        rw [Finset.sum_comm]; rfl
    _ ≤ ∑ a, (Fintype.card A * (m a ^ 2 / (2 * Fintype.card G)) + lam * Fintype.card A * m a) :=
        Finset.sum_le_sum (fun a _ => each a)
    _ = Fintype.card A * (∑ a, m a ^ 2) / (2 * Fintype.card G) +
          lam * Fintype.card A * ∑ a, m a := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div]
        ring
    _ ≤ _ := by
        rw [hS]
        have := sum_sq_le_sq_sum' m (fun a => Finset.sum_nonneg (fun _ _ => ind_nonneg _))
        have h2 : Fintype.card A * (∑ a, m a ^ 2) / (2 * Fintype.card G) ≤
            Fintype.card A * (∑ a, m a) ^ 2 / (2 * Fintype.card G) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left this hD
        linarith

lemma F4B (lam : ℝ) (hlam : 0 ≤ lam)
    (hL : ∀ u v : G → ℝ, ∑ g, u g = 0 → ∑ g, v g = 0 →
      |∑ g, ∑ a, u g * v (φ a * g)| ≤
        lam * Fintype.card A * √(∑ g, u g ^ 2) * √(∑ g, v g ^ 2)) :
    ∑ v, ∑ b, (if dB φ W v b then (1 : ℝ) else 0) * PB φ W v b ≤
      Fintype.card A * (∑ v, nB φ W v) ^ 2 / (2 * Fintype.card G) +
        lam * Fintype.card A * ∑ v, nB φ W v := by
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hD : (0 : ℝ) ≤ Fintype.card A := by positivity
  set m : A → ℝ := fun b => ∑ v, (if dB φ W v b then (1 : ℝ) else 0) with hm
  have hS : ∑ v, nB φ W v = ∑ b, m b := by
    simp only [nB, hm]; rw [Finset.sum_comm]
  have each : ∀ b, ∑ v, (if dB φ W v b then (1 : ℝ) else 0) *
      ∑ a, (if dB φ W (Anb φ v a) b then (1 : ℝ) else 0) ≤
      Fintype.card A * (m b ^ 2 / (2 * Fintype.card G)) + lam * Fintype.card A * m b := by
    intro b
    have := vertexA_bound φ lam hlam hL (fun v => if dB φ W v b then (1 : ℝ) else 0)
      (fun v => ind_nonneg _)
    simp only [ind_sq] at this
    exact this
  calc ∑ v, ∑ b, (if dB φ W v b then (1 : ℝ) else 0) * PB φ W v b
      = ∑ b, ∑ v, (if dB φ W v b then (1 : ℝ) else 0) *
          ∑ a, (if dB φ W (Anb φ v a) b then (1 : ℝ) else 0) := by
        rw [Finset.sum_comm]; rfl
    _ ≤ ∑ b, (Fintype.card A * (m b ^ 2 / (2 * Fintype.card G)) + lam * Fintype.card A * m b) :=
        Finset.sum_le_sum (fun b _ => each b)
    _ = Fintype.card A * (∑ b, m b ^ 2) / (2 * Fintype.card G) +
          lam * Fintype.card A * ∑ b, m b := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div]
        ring
    _ ≤ _ := by
        rw [hS]
        have := sum_sq_le_sq_sum' m (fun b => Finset.sum_nonneg (fun _ _ => ind_nonneg _))
        have h2 : Fintype.card A * (∑ b, m b ^ 2) / (2 * Fintype.card G) ≤
            Fintype.card A * (∑ b, m b) ^ 2 / (2 * Fintype.card G) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left this hD
        linarith

lemma F3 (lam : ℝ) (hlam : 0 ≤ lam)
    (hL : ∀ u v : G → ℝ, ∑ g, u g = 0 → ∑ g, v g = 0 →
      |∑ g, ∑ a, u g * v (φ a * g)| ≤
        lam * Fintype.card A * √(∑ g, u g ^ 2) * √(∑ g, v g ^ 2))
    (hR : ∀ u v : G → ℝ, ∑ g, u g = 0 → ∑ g, v g = 0 →
      |∑ g, ∑ a, u g * v (g * φ a)| ≤
        lam * Fintype.card A * √(∑ g, u g ^ 2) * √(∑ g, v g ^ 2)) :
    ∑ v, (nA φ W v + nB φ W v) * ((∑ a, nB φ W (Anb φ v a)) + ∑ b, nA φ W (Bnb φ v b)) ≤
      2 * Fintype.card A * ((∑ v, nA φ W v + ∑ v, nB φ W v) ^ 2 / (4 * Fintype.card G) +
        lam * (2 * Fintype.card A * (∑ v, nA φ W v + ∑ v, nB φ W v))) := by
  have hD : (0 : ℝ) ≤ Fintype.card A := by positivity
  have vb := vertex_bound φ lam hlam hL hR (fun v => nA φ W v + nB φ W v)
  have hsum : ∑ v, (nA φ W v + nB φ W v) = ∑ v, nA φ W v + ∑ v, nB φ W v :=
    Finset.sum_add_distrib
  have hsq : ∑ v, (nA φ W v + nB φ W v) ^ 2 ≤
      2 * Fintype.card A * (∑ v, nA φ W v + ∑ v, nB φ W v) := by
    rw [← hsum, Finset.mul_sum]
    apply Finset.sum_le_sum; intro v _
    have := nA_nonneg φ W v; have := nB_nonneg φ W v
    have := nA_le φ W v; have := nB_le φ W v
    nlinarith
  have hle : ∑ v, (nA φ W v + nB φ W v) * ((∑ a, nB φ W (Anb φ v a)) + ∑ b, nA φ W (Bnb φ v b)) ≤
      ∑ v, (nA φ W v + nB φ W v) * ((∑ a, (nA φ W (Anb φ v a) + nB φ W (Anb φ v a))) +
        ∑ b, (nA φ W (Bnb φ v b) + nB φ W (Bnb φ v b))) := by
    apply Finset.sum_le_sum; intro v _
    apply mul_le_mul_of_nonneg_left _ (add_nonneg (nA_nonneg φ W v) (nB_nonneg φ W v))
    apply add_le_add
    · exact Finset.sum_le_sum (fun a _ => by linarith [nA_nonneg φ W (Anb φ v a)])
    · exact Finset.sum_le_sum (fun b _ => by linarith [nB_nonneg φ W (Bnb φ v b)])
  refine hle.trans (vb.trans ?_)
  rw [hsum]
  have hl : 0 ≤ 2 * (Fintype.card A : ℝ) * lam := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hsq hl]

end Comb

end SATotalCoeffLB.L15.LAaux


open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open SATotalCoeffLB.L15.LAaux

theorem solution {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (φ : A → G) (lam : ℝ) (hlam : 0 ≤ lam)
    (hL : ∀ u v : G → ℝ, ∑ g, u g = 0 → ∑ g, v g = 0 →
      |∑ g, ∑ a, u g * v (φ a * g)| ≤
        lam * Fintype.card A * √(∑ g, u g ^ 2) * √(∑ g, v g ^ 2))
    (hR : ∀ u v : G → ℝ, ∑ g, u g = 0 → ∑ g, v g = 0 →
      |∑ g, ∑ a, u g * v (g * φ a)| ≤
        lam * Fintype.card A * √(∑ g, u g ^ 2) * √(∑ g, v g ^ 2))
    (C₀ : Submodule (ZMod 2) (A → ZMod 2)) (δ₀ κ₀ : ℝ) (hδ₀ : 0 < δ₀) (hκ₀ : 0 < κ₀)
    (hd : ∀ z ∈ C₀, z ≠ 0 →
      δ₀ * Fintype.card A ≤ ((Finset.univ.filter fun a => z a ≠ 0).card : ℝ))
    (hagr : ∀ w₁ w₂ : A → A → ZMod 2, (∀ a, w₁ a ∈ C₀) → (∀ b, (fun a => w₂ a b) ∈ C₀) →
      ∃ w : A → A → ZMod 2, (∀ a, w a ∈ C₀) ∧ (∀ b, (fun a => w a b) ∈ C₀) ∧
        κ₀ * Fintype.card A * (((Finset.univ.filter fun a => w₁ a ≠ w a).card : ℝ) +
          ((Finset.univ.filter fun b => (fun a => w₂ a b) ≠ (fun a => w a b)).card : ℝ)) ≤
        ((Finset.univ.filter fun p : A × A => w₁ p.1 p.2 ≠ w₂ p.1 p.2).card : ℝ))
    (W : Fin 2 → Fin 2 → G → A → A → ZMod 2)
    (hW : ∀ i j g, (∀ a, W i j g a ∈ C₀) ∧ ∀ b, (fun a => W i j g a b) ∈ C₀)
    (hopt : ∀ (i j : Fin 2) (g : G) (w : A → A → ZMod 2),
      (∀ a, w a ∈ C₀) → (∀ b, (fun a => w a b) ∈ C₀) →
      (Finset.univ.filter fun a =>
          W i j g a ≠ (if i = 0 then W 1 j (φ a * g) a else W 0 j ((φ a)⁻¹ * g) a)).card +
        (Finset.univ.filter fun b => (fun a => W i j g a b) ≠
          (if j = 0 then fun a => W i 1 (g * φ b) a b else fun a => W i 0 (g * (φ b)⁻¹) a b)).card ≤
      (Finset.univ.filter fun a =>
          w a ≠ (if i = 0 then W 1 j (φ a * g) a else W 0 j ((φ a)⁻¹ * g) a)).card +
        (Finset.univ.filter fun b => (fun a => w a b) ≠
          (if j = 0 then fun a => W i 1 (g * φ b) a b else fun a => W i 0 (g * (φ b)⁻¹) a b)).card)
    (hdisp : (∃ j g a, W 0 j g a ≠ W 1 j (φ a * g) a) ∨
      ∃ i g b, (fun a => W i 0 g a b) ≠ (fun a => W i 1 (g * φ b) a b)) :
    (κ₀ / (8 + κ₀) * δ₀ - lam) * Fintype.card G ≤
      ((Finset.univ.filter fun p : Fin 2 × G × A =>
          W 0 p.1 p.2.1 p.2.2 ≠ W 1 p.1 (φ p.2.2 * p.2.1) p.2.2).card : ℝ) +
      ((Finset.univ.filter fun p : Fin 2 × G × A =>
          (fun a => W p.1 0 p.2.1 a p.2.2) ≠ (fun a => W p.1 1 (p.2.1 * φ p.2.2) a p.2.2)).card : ℝ) := by
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hD1 : (1 : ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos
  have sA := SATotalCoeffLB.L15.LAaux.sum_nA φ W
  have sB := SATotalCoeffLB.L15.LAaux.sum_nB φ W
  have f1A := sum410A φ W C₀ hW δ₀ hd
  have f1B := sum410B φ W C₀ hW δ₀ hd
  have f4A := F4A φ W lam hlam hR
  have f4B := F4B φ W lam hlam hL
  have f3 := F3 φ W lam hlam hL hR
  have f2' : ∀ v, 2 * κ₀ * (Fintype.card A : ℝ) * (nA φ W v * nB φ W v) ≤
      (nA φ W v + nB φ W v) * ((∑ a, nB φ W (Anb φ v a)) + ∑ b, nA φ W (Bnb φ v b)) := by
    intro v
    have c := claim411 φ W C₀ hW κ₀ hκ₀ hagr hopt v
    have a0 := nA_nonneg φ W v
    have b0 := nB_nonneg φ W v
    have hk : 0 ≤ κ₀ * (Fintype.card A : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left c a0, mul_le_mul_of_nonneg_left c b0,
      mul_nonneg hk (sq_nonneg (nA φ W v)), mul_nonneg hk (sq_nonneg (nB φ W v))]
  have f2 := Finset.sum_le_sum (fun v (_ : v ∈ Finset.univ) => f2' v)
  rw [← Finset.mul_sum] at f2
  have hSA0 : 0 ≤ ∑ v, nA φ W v := Finset.sum_nonneg (fun v _ => nA_nonneg φ W v)
  have hSB0 : 0 ≤ ∑ v, nB φ W v := Finset.sum_nonneg (fun v _ => nB_nonneg φ W v)
  have hρ1 : 1 ≤ ((Finset.univ.filter fun p : Fin 2 × G × A =>
          W 0 p.1 p.2.1 p.2.2 ≠ W 1 p.1 (φ p.2.2 * p.2.1) p.2.2).card : ℝ) +
      ((Finset.univ.filter fun p : Fin 2 × G × A =>
          (fun a => W p.1 0 p.2.1 a p.2.2) ≠ (fun a => W p.1 1 (p.2.1 * φ p.2.2) a p.2.2)).card : ℝ) := by
    have h0A : (0 : ℝ) ≤ ((Finset.univ.filter fun p : Fin 2 × G × A =>
          W 0 p.1 p.2.1 p.2.2 ≠ W 1 p.1 (φ p.2.2 * p.2.1) p.2.2).card : ℝ) := by positivity
    have h0B : (0 : ℝ) ≤ ((Finset.univ.filter fun p : Fin 2 × G × A =>
          (fun a => W p.1 0 p.2.1 a p.2.2) ≠ (fun a => W p.1 1 (p.2.1 * φ p.2.2) a p.2.2)).card : ℝ) := by
      positivity
    rcases hdisp with ⟨j, g, a, h⟩ | ⟨i, g, b, h⟩
    · have : (1 : ℝ) ≤ ((Finset.univ.filter fun p : Fin 2 × G × A =>
          W 0 p.1 p.2.1 p.2.2 ≠ W 1 p.1 (φ p.2.2 * p.2.1) p.2.2).card : ℝ) := by
        norm_cast
        exact Finset.card_pos.mpr ⟨(j, g, a), by simpa using h⟩
      linarith
    · have : (1 : ℝ) ≤ ((Finset.univ.filter fun p : Fin 2 × G × A =>
          (fun a => W p.1 0 p.2.1 a p.2.2) ≠ (fun a => W p.1 1 (p.2.1 * φ p.2.2) a p.2.2)).card : ℝ) := by
        norm_cast
        exact Finset.card_pos.mpr ⟨(i, g, b), by simpa using h⟩
      linarith
  generalize ((Finset.univ.filter fun p : Fin 2 × G × A =>
          W 0 p.1 p.2.1 p.2.2 ≠ W 1 p.1 (φ p.2.2 * p.2.1) p.2.2).card : ℝ) = RA at sA hρ1 ⊢
  generalize ((Finset.univ.filter fun p : Fin 2 × G × A =>
          (fun a => W p.1 0 p.2.1 a p.2.2) ≠ (fun a => W p.1 1 (p.2.1 * φ p.2.2) a p.2.2)).card : ℝ) = RB
    at sB hρ1 ⊢
  generalize ∑ v, nA φ W v = SA at sA f1A f1B f4A f3 hSA0
  generalize ∑ v, nB φ W v = SB at sB f1A f1B f4B f3 hSB0
  generalize ∑ v, nA φ W v * nB φ W v = Z at f1A f1B f2
  generalize ∑ v, ∑ a, (if dA φ W v a then (1 : ℝ) else 0) * PA φ W v a = YA at f1A f4A
  generalize ∑ v, ∑ b, (if dB φ W v b then (1 : ℝ) else 0) * PB φ W v b = YB at f1B f4B
  generalize ∑ v, (nA φ W v + nB φ W v) * ((∑ a, nB φ W (Anb φ v a)) + ∑ b, nA φ W (Bnb φ v b))
    = X at f2 f3
  generalize (Fintype.card G : ℝ) = N at hN f4A f4B f3 ⊢
  generalize (Fintype.card A : ℝ) = D at hD1 f1A f1B f4A f4B f3 f2 ⊢
  clear hopt hagr hd hW hL hR f2'
  have hD0 : 0 < D := by linarith
  have hSAB : SA + SB = 2 * (RA + RB) := by rw [sA, sB]; ring
  generalize RA + RB = ρ at hSAB hρ1 ⊢
  have hρ0 : 0 < ρ := by linarith
  have h1 : δ₀ * D * (2 * ρ) ≤ 4 * Z + (YA + YB) := by rw [← hSAB]; linarith
  have h3 : X * N ≤ 2 * D * ρ ^ 2 + 8 * lam * D ^ 2 * ρ * N := by
    rw [hSAB] at f3
    have e : 2 * D * ((2 * ρ) ^ 2 / (4 * N) + lam * (2 * D * (2 * ρ))) * N =
        2 * D * ρ ^ 2 + 8 * lam * D ^ 2 * ρ * N := by field_simp; ring
    rw [← e]; exact mul_le_mul_of_nonneg_right f3 hN.le
  have h4 : (YA + YB) * N ≤ 2 * D * ρ ^ 2 + 2 * lam * D * ρ * N := by
    have e1 : (D * SA ^ 2 / (2 * N) + lam * D * SA + (D * SB ^ 2 / (2 * N) + lam * D * SB)) * N =
        D * (SA ^ 2 + SB ^ 2) / 2 + lam * D * (SA + SB) * N := by field_simp; ring
    have hle := mul_le_mul_of_nonneg_right (add_le_add f4A f4B) hN.le
    rw [e1] at hle
    have hsq : SA ^ 2 + SB ^ 2 ≤ (SA + SB) ^ 2 := by nlinarith
    rw [hSAB] at hle hsq
    have h5 : D * (SA ^ 2 + SB ^ 2) / 2 ≤ D * (2 * ρ) ^ 2 / 2 := by
      have := mul_le_mul_of_nonneg_left hsq hD0.le
      linarith
    have h6 : D * (2 * ρ) ^ 2 / 2 = 2 * D * ρ ^ 2 := by ring
    have h7 : lam * D * (2 * ρ) * N = 2 * lam * D * ρ * N := by ring
    linarith
  have m1 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ κ₀ * D * N)
  have m2 := mul_le_mul_of_nonneg_left f2 (by positivity : (0 : ℝ) ≤ 2 * N)
  have m3 := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 2)
  have m4 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ κ₀ * D)
  have key : (2 * D * ρ) * (κ₀ * δ₀ * D * N) ≤
      (2 * D * ρ) * (2 * ρ + 8 * lam * D * N + κ₀ * D * ρ + κ₀ * lam * D * N) := by
    nlinarith [m1, m2, m3, m4]
  have key2 := le_of_mul_le_mul_left key (by positivity)
  have key3 : D * (κ₀ * δ₀ * N) ≤ D * ((8 + κ₀) * (ρ + lam * N)) := by
    nlinarith [key2]
  have key4 := le_of_mul_le_mul_left key3 hD0
  have h8 : (0 : ℝ) < 8 + κ₀ := by linarith
  have : κ₀ / (8 + κ₀) * δ₀ * N ≤ ρ + lam * N := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ h8]; linarith [key4]
  linarith [this]
