-- Prove2me | solution 1 for LeeYangGap.SpectralGap.trotterConnected_eq_moments
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:16:22.495277+00:00
-- url     : https://prove2.me/submissions/4f64634f-7fe7-4e40-8477-c0ea3cf1dd41

import Mathlib
import Definitions.hex_47.hex_9a.Def_LeeYangGap_SpectralGap_LYTools
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section
open LeeYangGap.SpectralGap

theorem L45_Z_diag {n : ℕ} (i : Fin n) :
    (Z i : QOp n) = Matrix.diagonal (fun x => DrezetGHZ.pauliZ (x i) (x i)) := by
  ext x y
  simp only [Z, atSite, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [if_neg hxy]
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ y j := by
      by_contra hc; push Not at hc; exact hxy (funext hc)
    by_cases hji : j = i
    · subst hji
      have : DrezetGHZ.pauliZ (x j) (y j) = 0 := by
        revert hj; generalize x j = a; generalize y j = b
        fin_cases a <;> fin_cases b <;> simp [DrezetGHZ.pauliZ]
      rw [this, zero_mul]
    · apply mul_eq_zero_of_right
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [hji, hj]

theorem L45_fieldSum_diag (n : ℕ) :
    fieldSum n = Matrix.diagonal (fun x : Config n => ∑ i, DrezetGHZ.pauliZ (x i) (x i)) := by
  unfold fieldSum
  simp_rw [L45_Z_diag]
  ext x y
  rw [Matrix.sum_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [Matrix.diagonal_apply, hxy]

theorem L45_mexp_field (n : ℕ) (c : ℂ) :
    mexp (c • fieldSum n) = Matrix.diagonal
      (fun x : Config n => Complex.exp (c * ∑ i, DrezetGHZ.pauliZ (x i) (x i))) := by
  unfold mexp
  rw [L45_fieldSum_diag, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 1
  funext x
  rw [Pi.coe_exp]
  simp [Complex.exp_eq_exp_ℂ]

theorem L45_zProduct_comm_diag {n : ℕ} (S : Finset (Fin n)) (d : Config n → ℂ) :
    zProduct S * Matrix.diagonal d = Matrix.diagonal d * zProduct S := by
  unfold zProduct
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; funext x; ring

theorem L45_layerL_isUnit {n : ℕ} (B : System n) (ε : ℝ) : IsUnit (layerL B ε) := by
  unfold layerL
  induction B with
  | nil => simp
  | cons b B ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (Matrix.isUnit_exp _).mul ih

theorem L45_inserted_eq {n : ℕ} (B : System n) (h ε : ℝ) (S : Finset (Fin n)) :
    insertedStep B h ε S = conjugatedZ B ε S * trotterStep B h ε := by
  have hU := L45_layerL_isUnit B ε
  have hdet : IsUnit (layerL B ε).det := (Matrix.isUnit_iff_isUnit_det _).1 hU
  unfold insertedStep conjugatedZ trotterStep
  simp only
  rw [L45_mexp_field]
  have hc := L45_zProduct_comm_diag S
    (fun x : Config n => Complex.exp ((ε * h : ℂ) * ∑ i, DrezetGHZ.pauliZ (x i) (x i)))
  calc layerL B ε * Matrix.diagonal _ * zProduct S * (layerL B ε)ᴴ
      = layerL B ε * zProduct S * ((layerL B ε)⁻¹ * layerL B ε) * Matrix.diagonal
          (fun x : Config n => Complex.exp ((ε * h : ℂ) * ∑ i, DrezetGHZ.pauliZ (x i) (x i))) *
          (layerL B ε)ᴴ := by
        rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one, Matrix.mul_assoc (layerL B ε) (zProduct S), hc]
        simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem solution {n : ℕ} (B : System n) (h β : ℝ) (M : ℕ)
    (S : Finset (Fin n)) (k : ℕ) (hk : 1 ≤ k) (hkM : k < M) :
    trotterConnected B h β M S k =
      trotterMomentTwo B h β M S k - (trotterMomentOne B h β M S) ^ 2 := by
  unfold trotterConnected trotterMomentTwo trotterMomentOne
  simp only
  rw [L45_inserted_eq]
  set I := conjugatedZ B (stepSize β M) S
  set R := trotterStep B h (stepSize β M)
  have e1 : I * R * R ^ (k - 1) * (I * R) * R ^ (M - k - 1) = I * R ^ k * I * R ^ (M - k) := by
    obtain ⟨a, rfl⟩ : ∃ a, k = a + 1 := ⟨k - 1, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, M - (a + 1) = b + 1 := ⟨M - (a+1) - 1, by omega⟩
    rw [hb, show a + 1 - 1 = a by omega, show b + 1 - 1 = b by omega, pow_succ', pow_succ']
    simp only [Matrix.mul_assoc]
  have e2 : I * R * R ^ (M - 1) = I * R ^ M := by
    obtain ⟨b, hb⟩ : ∃ b, M = b + 1 := ⟨M - 1, by omega⟩
    rw [hb, show b + 1 - 1 = b by omega, pow_succ', Matrix.mul_assoc]
  rw [e1, e2]
