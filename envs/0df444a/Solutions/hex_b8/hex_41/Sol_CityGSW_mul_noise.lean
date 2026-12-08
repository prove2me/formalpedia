-- Prove2me | solution 1 for CityGSW.mul_noise
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:33:41.474913+00:00
-- url     : https://prove2.me/submissions/4db10f49-469c-42ca-a12c-e10113251ab4

import Mathlib
import Definitions.hex_1b.hex_5d.Def_CityGSW

namespace CityGSW

open Matrix

/-! ### centred absolute value -/

lemma g_absZ_zero {k : ℕ} : absZ (0 : Zq k) = 0 := by simp [absZ]

lemma g_absZ_neg {k : ℕ} (a : Zq k) : absZ (-a) = absZ a := by
  unfold absZ; exact ZMod.natAbs_valMinAbs_neg a

lemma g_absZ_le_of_cast {k : ℕ} (a : Zq k) (y : ℤ) (h : a = (y : Zq k)) :
    absZ a ≤ y.natAbs := by
  unfold absZ
  refine ZMod.natAbs_min_of_le_div_two (2 ^ k) a.valMinAbs y ?_ (ZMod.natAbs_valMinAbs_le a)
  rw [ZMod.coe_valMinAbs]; exact h

lemma g_absZ_add_le {k : ℕ} (a b : Zq k) : absZ (a + b) ≤ absZ a + absZ b := by
  refine (g_absZ_le_of_cast (a + b) (a.valMinAbs + b.valMinAbs) ?_).trans (Int.natAbs_add_le _ _)
  push_cast; simp

lemma g_absZ_mul_le {k : ℕ} (a b : Zq k) : absZ (a * b) ≤ absZ a * absZ b := by
  refine (g_absZ_le_of_cast (a * b) (a.valMinAbs * b.valMinAbs) ?_).trans
    (le_of_eq (Int.natAbs_mul _ _))
  push_cast; simp

lemma g_absZ_one_le {k : ℕ} : absZ (1 : Zq k) ≤ 1 := by
  simpa using g_absZ_le_of_cast (1 : Zq k) 1 (by simp)

lemma g_absZ_bitq_le {k : ℕ} (b : Bool) : absZ (bitq k b) ≤ 1 := by
  cases b
  · simp [bitq, g_absZ_zero]
  · simpa [bitq] using g_absZ_one_le (k := k)

lemma g_absZ_sum_le {k : ℕ} {α : Type*} (s : Finset α) (f : α → Zq k) :
    absZ (∑ x ∈ s, f x) ≤ ∑ x ∈ s, absZ (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [g_absZ_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (g_absZ_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- a vector with entries bounded by `B` times a `0/1` matrix column. -/
lemma g_absZ_dot_le {k : ℕ} {α : Type*} [Fintype α] (e : α → Zq k) (r : α → Zq k) (B : ℕ)
    (he : ∀ x, absZ (e x) ≤ B) (hr : ∀ x, r x = 0 ∨ r x = 1) :
    absZ (∑ x, e x * r x) ≤ Fintype.card α * B := by
  refine (g_absZ_sum_le _ _).trans ?_
  rw [← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum (fun x _ => ?_)
  rcases hr x with h | h
  · simp [h, g_absZ_zero]
  · simpa [h] using he x

/-! ### gadget -/

lemma g_bits_sum (m : ℕ) : ∀ k : ℕ,
    ∑ j ∈ Finset.range k, 2 ^ j * (if m.testBit j then 1 else 0) = m % 2 ^ k
  | 0 => by simp [Nat.mod_one]
  | k + 1 => by
    rw [Finset.sum_range_succ, g_bits_sum m k, Nat.mod_pow_succ,
      Nat.testBit_eq_decide_div_mod_eq]
    congr 2
    rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ k) with h | h <;> simp [h]

lemma g_G_mul_Ginv {ι κ : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (C : Matrix ι κ (Zq k)) :
    G ι k * Ginv C = C := by
  ext i c
  simp only [Matrix.mul_apply, G, Ginv, Fintype.sum_prod_type, ite_mul, zero_mul]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  have h1 : ∀ j : Fin k, (2 : Zq k) ^ (j : ℕ) * (if (C i c).val.testBit j then (1 : Zq k) else 0)
      = ((2 ^ (j : ℕ) * (if (C i c).val.testBit j then 1 else 0) : ℕ) : Zq k) := by
    intro j
    split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun j _ => h1 j), ← Nat.cast_sum,
    Fin.sum_univ_eq_sum_range (fun j => 2 ^ j * (if (C i c).val.testBit j then 1 else 0)) k,
    g_bits_sum, Nat.mod_eq_of_lt (ZMod.val_lt (C i c)), ZMod.natCast_zmod_val]

lemma g_Ginv_bit {ι κ : Type} {k : ℕ} (C : Matrix ι κ (Zq k)) (p : ι × Fin k) (c : κ) :
    Ginv C p c = 0 ∨ Ginv C p c = 1 := by
  unfold Ginv; split_ifs <;> simp

theorem g_mul_error {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (t : ι → Zq k)
    (C₁ C₂ : CT ι k) (μ₁ μ₂ : Zq k) :
    err t (mul C₁ C₂) (μ₁ * μ₂) = err t C₁ μ₁ ᵥ* Ginv C₂ + μ₁ • err t C₂ μ₂ := by
  unfold err mul
  have h : (t ᵥ* G ι k) ᵥ* Ginv C₂ = t ᵥ* C₂ := by
    rw [Matrix.vecMul_vecMul, g_G_mul_Ginv]
  rw [Matrix.sub_vecMul, Matrix.smul_vecMul, h, Matrix.vecMul_vecMul, smul_sub, smul_smul]
  abel

theorem g_mul_noise {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (t : ι → Zq k)
    (C₁ C₂ : CT ι k) (μ₁ μ₂ : Zq k) (B₁ B₂ : ℕ)
    (h₁ : Noisy t C₁ μ₁ B₁) (h₂ : Noisy t C₂ μ₂ B₂) :
    Noisy t (mul C₁ C₂) (μ₁ * μ₂) (Fintype.card ι * k * B₁ + absZ μ₁ * B₂) := by
  intro p
  rw [g_mul_error]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine (g_absZ_add_le _ _).trans (Nat.add_le_add ?_ ?_)
  · have := g_absZ_dot_le (err t C₁ μ₁) (fun x => Ginv C₂ x p) B₁ h₁ (fun x => g_Ginv_bit C₂ x p)
    simpa [Matrix.vecMul, dotProduct, Fintype.card_prod] using this
  · exact (g_absZ_mul_le _ _).trans (Nat.mul_le_mul_left _ (h₂ p))

theorem g_fresh_noise {ι : Type} [Fintype ι] [DecidableEq ι] {k m : ℕ} (t : ι → Zq k)
    (A : Matrix ι (Fin m) (Zq k)) (B : ℕ) (hA : ∀ j, absZ ((t ᵥ* A) j) ≤ B)
    (μ : Zq k) (R : Matrix (Fin m) (ι × Fin k) Bool) :
    Noisy t (enc A μ R) μ (m * B) := by
  intro p
  have h : err t (enc A μ R) μ = (t ᵥ* A) ᵥ* bmat k R := by
    unfold err enc
    rw [Matrix.vecMul_add, Matrix.vecMul_smul, Matrix.vecMul_vecMul]; abel
  rw [h]
  have := g_absZ_dot_le (t ᵥ* A) (fun x => bmat k R x p) B hA
    (fun x => by cases hR : R x p <;> simp [bmat, bitq, hR])
  simpa [Matrix.vecMul, dotProduct] using this

end CityGSW

open CityGSW Matrix in
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (t : ι → Zq k)
    (C₁ C₂ : CT ι k) (μ₁ μ₂ : Zq k) (B₁ B₂ : ℕ)
    (h₁ : Noisy t C₁ μ₁ B₁) (h₂ : Noisy t C₂ μ₂ B₂) :
    Noisy t (mul C₁ C₂) (μ₁ * μ₂) (Fintype.card ι * k * B₁ + absZ μ₁ * B₂) :=
  CityGSW.g_mul_noise t C₁ C₂ μ₁ μ₂ B₁ B₂ h₁ h₂
