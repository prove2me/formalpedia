-- Prove2me | solution 1 for CEPolytopeHard.Red.geo_basic
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:26:25.578526+00:00
-- url     : https://prove2.me/submissions/ccdc2088-8887-4b60-bfb5-ab46ed0b9876

import Mathlib
import Definitions.hex_39.hex_db.Def_CEPolytopeHard_IsStochastic
import Definitions.hex_53.hex_50.Def_CEPolytopeHard_geo
set_option autoImplicit false
namespace GeoA
open CEPolytopeHard Matrix
variable {k : ℕ}
theorem det_ne {P : Matrix (Fin k) (Fin k) ℝ} (hP : IsStochastic P) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    (1 - c • P).det ≠ 0 := by
  apply det_ne_zero_of_sum_row_lt_diag
  intro i
  have hrow := hP.2 i
  have hsplit : ∑ j ∈ Finset.univ.erase i, P i j = 1 - P i i := by
    rw [← hrow, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; ring
  have hoff : ∀ j ∈ Finset.univ.erase i, ‖(1 - c • P) i j‖ = c * P i j := by
    intro j hj
    have hji : i ≠ j := fun h => (Finset.mem_erase.1 hj).1 h.symm
    simp [Matrix.sub_apply, hji, Real.norm_eq_abs, abs_of_nonneg hc0, abs_of_nonneg (hP.1 i j)]
  rw [Finset.sum_congr rfl hoff, ← Finset.mul_sum, hsplit]
  have hPii : P i i ≤ 1 := by
    rw [← hrow]; exact Finset.single_le_sum (fun j _ => hP.1 i j) (Finset.mem_univ i)
  have hd : (1 - c • P) i i = 1 - c * P i i := by simp [Matrix.sub_apply]
  rw [hd, Real.norm_eq_abs, abs_of_pos (by nlinarith [hP.1 i i])]
  nlinarith [hP.1 i i]
theorem inv_nonneg_apply {P : Matrix (Fin k) (Fin k) ℝ} (hP : IsStochastic P) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (i j : Fin k) : 0 ≤ (1 - c • P)⁻¹ i j := by
  set A := (1 - c • P) with hA
  have hdet : IsUnit A.det := isUnit_iff_ne_zero.2 (det_ne hP hc0 hc1)
  set w : Fin k → ℝ := Pi.single j 1 with hw
  set u := A⁻¹ *ᵥ w with hu
  have hwn : ∀ a, 0 ≤ w a := by intro a; by_cases h : a = j <;> simp [hw, Pi.single_apply, h]
  have hAu : A *ᵥ u = w := by rw [hu, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have hfix : ∀ a, u a = w a + c * ∑ b, P a b * u b := by
    intro a
    have := congrFun hAu a
    simp only [hA, mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, sub_mul,
      Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
    rw [Finset.mul_sum]
    have h3 : ∑ x, c * P a x * u x = ∑ i, c * (P a i * u i) := Finset.sum_congr rfl fun _ _ => by ring
    linarith
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨i, Finset.mem_univ i⟩
  obtain ⟨a0, -, hmin⟩ := Finset.exists_min_image Finset.univ u hne
  have h1 : c * u a0 ≤ c * ∑ b, P a0 b * u b := by
    apply mul_le_mul_of_nonneg_left _ hc0
    calc u a0 = ∑ b, P a0 b * u a0 := by rw [← Finset.sum_mul, hP.2 a0, one_mul]
      _ ≤ ∑ b, P a0 b * u b := Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hmin b (Finset.mem_univ b)) (hP.1 a0 b)
  have h2 : 0 ≤ u a0 := by have := hfix a0; have := hwn a0; nlinarith
  have hui : 0 ≤ u i := le_trans h2 (hmin i (Finset.mem_univ i))
  have : u i = A⁻¹ i j := by
    simp [hu, hw, mulVec, dotProduct, Pi.single_apply]
  rw [← this]; exact hui
theorem geo_basic' {k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ) (hP : IsStochastic P) (t : ℝ)
    (ht0 : 0 < t) (ht1 : t ≤ 1) :
    IsUnit (1 - (1 - t) • P) ∧
    geo P t * (1 - (1 - t) • P) = t • (1 : Matrix (Fin k) (Fin k) ℝ) ∧
    (1 - (1 - t) • P) * geo P t = t • (1 : Matrix (Fin k) (Fin k) ℝ) ∧
    geo P t * P = P * geo P t ∧
    IsStochastic (geo P t) ∧
    (∀ μ : Fin k → ℝ, IsStationary P μ → IsStationary (geo P t) μ) ∧
    geo P 1 = 1 := by
  set A := (1 - (1 - t) • P) with hA
  have hc0 : 0 ≤ 1 - t := by linarith
  have hc1 : 1 - t < 1 := by linarith
  have hdet : IsUnit A.det := isUnit_iff_ne_zero.2 (det_ne hP hc0 hc1)
  have hunit : IsUnit A := (isUnit_iff_isUnit_det A).2 hdet
  have hl : geo P t * A = t • 1 := by
    simp only [geo]; rw [← hA, smul_mul_assoc, nonsing_inv_mul _ hdet]
  have hr : A * geo P t = t • 1 := by
    simp only [geo]; rw [← hA, mul_smul_comm, mul_nonsing_inv _ hdet]
  have hcommA : A * P = P * A := by
    simp only [hA, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
  have hcomm : geo P t * P = P * geo P t := by
    have hinv : A⁻¹ * P = P * A⁻¹ := by
      calc A⁻¹ * P = A⁻¹ * P * (A * A⁻¹) := by rw [mul_nonsing_inv _ hdet, mul_one]
        _ = A⁻¹ * (A * P) * A⁻¹ := by rw [hcommA]; simp only [Matrix.mul_assoc]
        _ = P * A⁻¹ := by rw [← Matrix.mul_assoc, nonsing_inv_mul _ hdet, one_mul]
    simp only [geo]; rw [← hA, smul_mul_assoc, mul_smul_comm, hinv]
  have hrowA : ∀ i, ∑ j, A i j = t := by
    intro i
    simp only [hA, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.mul_sum, hP.2 i]
    ring
  have hstoch : IsStochastic (geo P t) := by
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · simp only [geo, Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg ht0.le (inv_nonneg_apply hP hc0 hc1 i j)
    · have h := congrFun (congrFun hl i)
      have hsum : ∑ j, (geo P t * A) i j = t := by
        rw [hl]; simp [Matrix.smul_apply, Matrix.one_apply]
      have : ∑ j, (geo P t * A) i j = t * ∑ j, geo P t i j := by
        simp only [Matrix.mul_apply]
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, hrowA]
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [this] at hsum
      have := mul_left_cancel₀ ht0.ne' (hsum.trans (mul_one t).symm)
      exact this
  refine ⟨hunit, hl, hr, hcomm, hstoch, ?_, ?_⟩
  · intro μ hμ
    refine ⟨hμ.1, hμ.2.1, fun j => ?_⟩
    have hμA : ∀ b, ∑ a, μ a * A a b = t * μ b := by
      intro b
      simp only [hA, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have : ∑ a, μ a * ((1 - t) * P a b) = (1 - t) * μ b := by
        rw [← hμ.2.2 b, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
      rw [this]; ring
    have key : ∑ b, (∑ a, μ a * A a b) * geo P t b j = t * μ j := by
      have : ∑ b, (∑ a, μ a * A a b) * geo P t b j = ∑ a, μ a * (A * geo P t) a j := by
        simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [this, hr]; simp [Matrix.smul_apply, Matrix.one_apply]; ring
    simp only [hμA] at key
    have : t * ∑ i, μ i * geo P t i j = t * μ j := by
      rw [← key, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
    exact mul_left_cancel₀ ht0.ne' this
  · simp [geo]
end GeoA
open CEPolytopeHard in
theorem solution {k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ) (hP : IsStochastic P) (t : ℝ)
    (ht0 : 0 < t) (ht1 : t ≤ 1) :
    IsUnit (1 - (1 - t) • P) ∧
    geo P t * (1 - (1 - t) • P) = t • (1 : Matrix (Fin k) (Fin k) ℝ) ∧
    (1 - (1 - t) • P) * geo P t = t • (1 : Matrix (Fin k) (Fin k) ℝ) ∧
    geo P t * P = P * geo P t ∧
    IsStochastic (geo P t) ∧
    (∀ μ : Fin k → ℝ, IsStationary P μ → IsStationary (geo P t) μ) ∧
    geo P 1 = 1 := GeoA.geo_basic' P hP t ht0 ht1
