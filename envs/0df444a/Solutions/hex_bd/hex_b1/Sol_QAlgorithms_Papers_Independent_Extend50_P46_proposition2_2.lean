-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P46.proposition2_2
-- status  : ACCEPTED   (prove)
-- author  : @entmoot
-- created : 2026-12-15T00:56:25.179801+00:00
-- url     : https://prove2.me/submissions/a43e8680-c49a-478c-a516-4ad5b944b13d

import Definitions.hex_7a.hex_2d.Def_QAlgorithms_Papers_Independent_Extend50_P46

open QAlgorithms
open QAlgorithms.Papers
open QAlgorithms.Papers.Independent
open QAlgorithms.Papers.Independent.Extend50
open QAlgorithms.Papers.Independent.Extend50.P46

noncomputable section

open MeasureTheory

open scoped Matrix ComplexConjugate ComplexOrder

attribute [local instance] Classical.propDecidable Classical.decEq

lemma solution_innerMat {din : ℕ} (a b : Fin din) :
    (Matrix.of fun i i' : Fin din =>
      (Matrix.of fun p q : Fin din × Fin din =>
        if p.1 = p.2 ∧ q.1 = q.2 then (din : ℂ)⁻¹ else 0) (a, i) (b, i')) =
      (din : ℂ)⁻¹ • Matrix.single a b (1 : ℂ) := by
  ext i i'
  by_cases h1 : a = i <;> by_cases h2 : b = i' <;> simp [h1, h2]

lemma solution_choi_entry {din dout : ℕ}
    (N : Matrix (Fin din) (Fin din) ℂ →ₗ[ℂ] Matrix (Fin dout) (Fin dout) ℂ)
    (i j : Fin din) (x y : Fin dout) :
    normalizedChoiMatrix N (i, x) (j, y) = (din : ℂ)⁻¹ * N (Matrix.single i j (1 : ℂ)) x y := by
  have h : (Matrix.of fun a b : Fin din =>
      (Matrix.of fun p q : Fin din × Fin din =>
        if p.1 = p.2 ∧ q.1 = q.2 then (din : ℂ)⁻¹ else 0) (i, a) (j, b)) =
      (din : ℂ)⁻¹ • Matrix.single i j (1 : ℂ) := solution_innerMat i j
  show N (Matrix.of fun a b : Fin din =>
      (Matrix.of fun p q : Fin din × Fin din =>
        if p.1 = p.2 ∧ q.1 = q.2 then (din : ℂ)⁻¹ else 0) (i, a) (j, b)) x y = _
  rw [h, map_smul, Matrix.smul_apply, smul_eq_mul]

lemma solution_expand {din dout : ℕ} (hdin : din ≠ 0)
    (N : Matrix (Fin din) (Fin din) ℂ →ₗ[ℂ] Matrix (Fin dout) (Fin dout) ℂ)
    (X : Matrix (Fin din) (Fin din) ℂ) :
    N X = (din : ℂ) • (Matrix.of fun x y =>
        ∑ i, ∑ j, X i j * normalizedChoiMatrix N (i, x) (j, y)) := by
  have hX : X = ∑ i, ∑ j, X i j • Matrix.single i j (1 : ℂ) := by
    ext a b
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq']
  conv_lhs => rw [hX]
  ext x y
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, solution_choi_entry, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hdin)]

def solution_choiLin {din dout : ℕ} :
    (Matrix (Fin din) (Fin din) ℂ →ₗ[ℂ] Matrix (Fin dout) (Fin dout) ℂ) →ₗ[ℂ]
      Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ where
  toFun N := normalizedChoiMatrix N
  map_add' N M := by
    ext ⟨i, x⟩ ⟨j, y⟩
    simp [solution_choi_entry, mul_add]
  map_smul' c N := by
    ext ⟨i, x⟩ ⟨j, y⟩
    simp [solution_choi_entry]
    ring

def solution_chainLM {din dout : ℕ}
    (J : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ) :
    Matrix (Fin din) (Fin din) ℂ →ₗ[ℂ] Matrix (Fin dout) (Fin dout) ℂ where
  toFun Z := (din : ℂ) • (Matrix.of fun x y => ∑ i, ∑ j, Z i j * J (i, x) (j, y))
  map_add' Z W := by
    ext x y
    simp [add_mul, mul_add, Finset.sum_add_distrib]
  map_smul' c Z := by
    ext x y
    simp [Finset.mul_sum, mul_assoc, mul_left_comm]

def solution_chainLin {din dout : ℕ} :
    Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ →ₗ[ℂ]
      (Matrix (Fin din) (Fin din) ℂ →ₗ[ℂ] Matrix (Fin dout) (Fin dout) ℂ) where
  toFun J := solution_chainLM J
  map_add' J K := by
    apply LinearMap.ext
    intro Z
    ext x y
    simp [solution_chainLM, mul_add, Finset.sum_add_distrib]
  map_smul' c J := by
    apply LinearMap.ext
    intro Z
    ext x y
    simp [solution_chainLM, Finset.mul_sum, mul_assoc, mul_left_comm]

theorem solution (din dout : ℕ) (hdin : 1 ≤ din) (hdout : 1 ≤ dout) :
    (∃ e : (Matrix (Fin din) (Fin din) ℂ →ₗ[ℂ] Matrix (Fin dout) (Fin dout) ℂ)
        ≃ₗ[ℂ] Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ,
      ∀ N, e N = normalizedChoiMatrix N) ∧
    (∀ (N : Matrix (Fin din) (Fin din) ℂ →ₗ[ℂ] Matrix (Fin dout) (Fin dout) ℂ)
      (X : Matrix (Fin din) (Fin din) ℂ), IsChannel N →
      N X = (din : ℂ) • (Matrix.of fun x y =>
        ∑ i, ∑ j, X i j * normalizedChoiMatrix N (i,x) (j,y))) ∧
    (∀ a : ℕ, 1 ≤ a →
      ∀ (N : Matrix (Fin din) (Fin din) ℂ →ₗ[ℂ] Matrix (Fin dout) (Fin dout) ℂ)
        (X : Matrix (Fin a × Fin din) (Fin a × Fin din) ℂ), IsChannel N →
      idTensorSuperop (R := Fin a) N X = (din : ℂ) • (Matrix.of fun x y =>
        ∑ i, ∑ j, X (x.1,i) (y.1,j) * normalizedChoiMatrix N (i,x.2) (j,y.2))) := by
  have hdin' : din ≠ 0 := by omega
  have h1 : (solution_choiLin (din := din) (dout := dout)).comp
      (solution_chainLin (din := din) (dout := dout)) = LinearMap.id := by
    apply LinearMap.ext
    intro J
    ext ⟨i, x⟩ ⟨j, y⟩
    have hJ : solution_chainLM J (Matrix.single i j (1 : ℂ)) x y = (din : ℂ) * J (i, x) (j, y) := by
      simp [solution_chainLM, Matrix.single_apply, ite_and, Finset.sum_ite_eq']
    show normalizedChoiMatrix (solution_chainLM J) (i, x) (j, y) = J (i, x) (j, y)
    rw [solution_choi_entry]
    show (din : ℂ)⁻¹ * solution_chainLM J (Matrix.single i j (1 : ℂ)) x y = _
    rw [hJ]
    rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hdin'), one_mul]
  have h2 : (solution_chainLin (din := din) (dout := dout)).comp
      (solution_choiLin (din := din) (dout := dout)) = LinearMap.id := by
    apply LinearMap.ext
    intro N
    apply LinearMap.ext
    intro Z
    exact (solution_expand hdin' N Z).symm
  refine ⟨⟨LinearEquiv.ofLinearMap solution_choiLin solution_chainLin h1 h2, fun N => rfl⟩, ?_, ?_⟩
  · intro N X _
    exact solution_expand hdin' N X
  · intro a _ N X _
    ext p q
    have h := congrFun (congrFun
      (solution_expand hdin' N (Matrix.of fun i i' => X (p.1, i) (q.1, i'))) p.2) q.2
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul] at h
    exact h

end
