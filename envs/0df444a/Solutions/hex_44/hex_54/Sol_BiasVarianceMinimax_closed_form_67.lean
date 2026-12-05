-- Prove2me | solution 1 for BiasVarianceMinimax.closed_form_67
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T22:46:54.46792+00:00
-- url     : https://prove2.me/submissions/ef24e7ad-0d8b-4ec5-8821-4b73767d0bea

import Mathlib
import Definitions.hex_bc.hex_28.Def_BiasVarianceMinimax_IsOptimal
import Definitions.hex_bb.hex_7a.Def_BiasVarianceMinimax_weightStar

open BiasVarianceMinimax

namespace BVM67

/-- Weighted least-norm problem with two linear constraints, in closed form. -/
theorem alg {n : ℕ} (r m σ v : Fin n → ℝ) (hσ : ∀ i, 0 ≤ σ i) (hσr : ∀ i, σ i * r i = 1)
    (A B C D a : ℝ) (hA : A = ∑ i, r i * m i ^ 2) (hB : B = ∑ i, r i * m i) (hC : C = ∑ i, r i)
    (hD : D = A * C - B ^ 2) (hD0 : D ≠ 0) (l₁ l₂ : ℝ) (hl₁ : l₁ = (C * a - B) / D)
    (hl₂ : l₂ = (A - B * a) / D) (w : Fin n → ℝ) (hw : ∀ i, w i = r i * (l₁ * m i + l₂)) :
    ∑ i, w i * m i = a ∧ ∑ i, w i = 1 ∧ ∑ i, σ i * w i ^ 2 = (C * a ^ 2 - 2 * B * a + A) / D ∧
      (∑ i, v i * m i = a → ∑ i, v i = 1 → ∑ i, σ i * w i ^ 2 ≤ ∑ i, σ i * v i ^ 2) := by
  have hw1 : ∑ i, w i * m i = l₁ * A + l₂ * B := by
    simp only [hw, hA, hB, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hw2 : ∑ i, w i = l₁ * B + l₂ * C := by
    simp only [hw, hB, hC, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hmu : ∑ i, w i * m i = a := by
    rw [hw1]; rw [hl₁, hl₂]; field_simp; rw [hD]; ring
  have hsum : ∑ i, w i = 1 := by
    rw [hw2]; rw [hl₁, hl₂]; field_simp; rw [hD]; ring
  have hσw : ∀ i, σ i * w i = l₁ * m i + l₂ := fun i => by
    rw [hw, ← mul_assoc, hσr, one_mul]
  have hinner : ∀ u : Fin n → ℝ, ∑ i, σ i * w i * u i = l₁ * ∑ i, u i * m i + l₂ * ∑ i, u i := by
    intro u
    simp only [hσw, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hval : ∑ i, σ i * w i ^ 2 = l₁ * a + l₂ := by
    have := hinner w
    rw [hmu, hsum, mul_one] at this
    rw [← this]; exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨hmu, hsum, ?_, ?_⟩
  · rw [hval, hl₁, hl₂]; field_simp; ring
  · intro hv1 hv2
    have hv := hinner v
    rw [hv1, hv2, mul_one, ← hval] at hv
    have key : ∑ i, σ i * v i ^ 2 - ∑ i, σ i * w i ^ 2 = ∑ i, σ i * (v i - w i) ^ 2 := by
      have e : ∑ i, σ i * (v i - w i) ^ 2
          = ∑ i, σ i * v i ^ 2 - 2 * ∑ i, σ i * w i * v i + ∑ i, σ i * w i ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e, hv]; ring
    have : 0 ≤ ∑ i, σ i * (v i - w i) ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hσ i) (sq_nonneg _)
    linarith

/-- Lagrange identity for a positive weighted variance. -/
theorem det_pos {n : ℕ} (hn : 2 ≤ n) (r m : Fin n → ℝ) (hr : ∀ i, 0 < r i)
    (hm : m ⟨0, by omega⟩ ≠ m ⟨1, by omega⟩) :
    0 < (∑ i, r i * m i ^ 2) * (∑ i, r i) - (∑ i, r i * m i) ^ 2 := by
  have e : 2 * ((∑ i, r i * m i ^ 2) * (∑ i, r i) - (∑ i, r i * m i) ^ 2)
      = ∑ i, ∑ j, r i * r j * (m i - m j) ^ 2 := by
    have h1 : ∑ i, ∑ j, r i * r j * (m i - m j) ^ 2
        = ∑ i, ∑ j, (r i * m i ^ 2 * r j + r j * m j ^ 2 * r i - 2 * (r i * m i * (r j * m j))) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hf : ∀ i j, 0 ≤ r i * r j * (m i - m j) ^ 2 := fun i j =>
    mul_nonneg (mul_nonneg (hr i).le (hr j).le) (sq_nonneg _)
  have h01 : 0 < r ⟨0, by omega⟩ * r ⟨1, by omega⟩ * (m ⟨0, by omega⟩ - m ⟨1, by omega⟩) ^ 2 :=
    mul_pos (mul_pos (hr _) (hr _)) (by positivity [sub_ne_zero.mpr hm])
  have h1 : r ⟨0, by omega⟩ * r ⟨1, by omega⟩ * (m ⟨0, by omega⟩ - m ⟨1, by omega⟩) ^ 2
      ≤ ∑ j, r ⟨0, by omega⟩ * r j * (m ⟨0, by omega⟩ - m j) ^ 2 :=
    Finset.single_le_sum (f := fun j => r ⟨0, by omega⟩ * r j * (m ⟨0, by omega⟩ - m j) ^ 2)
      (fun j _ => hf _ j) (Finset.mem_univ _)
  have h2 : ∑ j, r ⟨0, by omega⟩ * r j * (m ⟨0, by omega⟩ - m j) ^ 2
      ≤ ∑ i, ∑ j, r i * r j * (m i - m j) ^ 2 :=
    Finset.single_le_sum (f := fun i => ∑ j, r i * r j * (m i - m j) ^ 2)
      (fun i _ => Finset.sum_nonneg fun j _ => hf i j) (Finset.mem_univ _)
  linarith

end BVM67

theorem solution (q₁ q₂ : ℝ) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (n₀ n : ℕ) (hn : 2 ≤ n) (a : ℝ) :
    muSum q₁ q₂ n₀ n (twoDecay q₁ q₂ n₀ n a) = a ∧
    ∑ j, twoDecay q₁ q₂ n₀ n a j = 1 ∧
    (∀ v : Fin n → ℝ, muSum q₁ q₂ n₀ n v = a → ∑ j, v j = 1 →
      sigmaSum q₁ q₂ n₀ n (twoDecay q₁ q₂ n₀ n a) ≤ sigmaSum q₁ q₂ n₀ n v) ∧
    sigmaSum q₁ q₂ n₀ n (twoDecay q₁ q₂ n₀ n a) = quadForm q₁ q₂ n₀ n a := by
  set t : Fin n → ℝ := fun i => runPoint n₀ i with ht_def
  have ht : ∀ i, 0 < t i := fun i => by simp only [ht_def, runPoint]; positivity
  set k₁ := kappaOne q₁ q₂
  set k₂ := kappaTwo q₁ q₂
  set p := alpha q₁ q₂ * q₁
  have hs : 2 * alpha q₁ q₂ * q₂ = k₂ := by
    simp only [k₂, alpha, kappaTwo]; field_simp
  have hp1 : (1 : ℝ) = k₂ + p + p := by
    simp only [k₂, p, alpha, kappaTwo]; field_simp; ring
  have hpk : k₁ = k₂ + p := by
    simp only [k₁, k₂, p, alpha, kappaTwo, kappaOne]; field_simp; ring
  set r : Fin n → ℝ := fun i => 1 / t i ^ k₂
  set m : Fin n → ℝ := fun i => 1 / t i ^ p
  set σ : Fin n → ℝ := fun i => t i ^ k₂
  set A := phi n₀ n 1
  set B := phi n₀ n k₁
  set C := phi n₀ n k₂
  have hA : A = ∑ i, r i * m i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have := ht i
    have e : t i ^ (1 : ℝ) = t i ^ k₂ * (t i ^ p) ^ 2 := by
      rw [sq, ← mul_assoc, ← Real.rpow_add this, ← Real.rpow_add this, ← hp1]
    simp only [r, m, t] at e ⊢
    rw [e]; field_simp
  have hB : B = ∑ i, r i * m i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have := ht i
    simp only [r, m]
    rw [hpk, Real.rpow_add this]
    simp only [t]; field_simp
  have hC : C = ∑ i, r i := rfl
  have hr : ∀ i, 0 < r i := fun i => by have := ht i; simp only [r]; positivity
  have hσ : ∀ i, 0 ≤ σ i := fun i => by have := ht i; simp only [σ]; positivity
  have hσr : ∀ i, σ i * r i = 1 := fun i => by
    have := ht i; simp only [σ, r]; field_simp
  have hm : m ⟨0, by omega⟩ ≠ m ⟨1, by omega⟩ := by
    have hp : 0 < p := by simp only [p, alpha]; positivity
    have h0 := ht ⟨0, by omega⟩
    have hlt : t ⟨0, by omega⟩ ^ p < t ⟨1, by omega⟩ ^ p :=
      Real.rpow_lt_rpow h0.le (by simp [t, runPoint]) hp
    simp only [m]
    intro h
    rw [div_eq_div_iff (Real.rpow_pos_of_pos h0 p).ne'
      (Real.rpow_pos_of_pos (ht ⟨1, by omega⟩) p).ne'] at h
    linarith
  set D := A * C - B ^ 2 with hD
  have hDpos : 0 < D := by
    rw [hD, hA, hB, hC]; exact BVM67.det_pos hn r m hr hm
  have hxi : xi q₁ q₂ n₀ n = D⁻¹ • !![C, -B; -B, A] := by
    rw [xi, Matrix.inv_def, Matrix.det_fin_two_of, Matrix.adjugate_fin_two_of,
      Ring.inverse_eq_inv']
    congr 1
    simp only [D]; ring
  have hl : ∀ i, twoDecay q₁ q₂ n₀ n a i
      = r i * ((C * a - B) / D * m i + (A - B * a) / D) := by
    intro i
    have := ht i
    simp only [twoDecay, hxi, r, m]
    rw [show kappaOne q₁ q₂ = kappaTwo q₁ q₂ + p from hpk, Real.rpow_add this]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [t]
    field_simp
    ring
  have hmuS : ∀ v : Fin n → ℝ, muSum q₁ q₂ n₀ n v = ∑ i, v i * m i := fun v =>
    Finset.sum_congr rfl fun i _ => by simp only [m, t]; ring
  have hsigS : ∀ v : Fin n → ℝ, sigmaSum q₁ q₂ n₀ n v = ∑ i, σ i * v i ^ 2 := fun v =>
    Finset.sum_congr rfl fun i _ => by simp only [σ, t, hs]
  have hq : quadForm q₁ q₂ n₀ n a = (C * a ^ 2 - 2 * B * a + A) / D := by
    simp only [quadForm, hxi]
    simp [Matrix.smul_apply]
    field_simp
    ring
  have key := fun v => BVM67.alg r m σ v hσ hσr A B C D a hA hB hC hD hDpos.ne' _ _ rfl rfl _ hl
  obtain ⟨h1, h2, h3, -⟩ := key 0
  refine ⟨by rw [hmuS]; exact h1, h2, ?_, by rw [hsigS, hq]; exact h3⟩
  intro v hv1 hv2
  rw [hsigS, hsigS]
  exact (key v).2.2.2 (by rw [← hmuS]; exact hv1) hv2
