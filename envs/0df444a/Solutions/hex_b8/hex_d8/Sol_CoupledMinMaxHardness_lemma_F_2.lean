-- Prove2me | solution 1 for CoupledMinMaxHardness.lemma_F_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:40:02.917526+00:00
-- url     : https://prove2.me/submissions/bc23c668-7b58-4c35-bd94-4934556fe14d

import Mathlib
import Definitions.hex_1b.hex_c3.Def_CoupledMinMaxHardness_Geometry
import Definitions.hex_b5.hex_b1.Def_CoupledMinMaxHardness_MatrixNorm

set_option autoImplicit false

open scoped Matrix

namespace CoupledMinMaxHardness.EX

theorem norm1_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ norm1 M :=
  Real.iSup_nonneg fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem normInf_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ normInf M :=
  Real.iSup_nonneg fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem col_le_norm1 {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    ∑ i, |M i j| ≤ norm1 M :=
  le_ciSup (f := fun j => ∑ i, |M i j|) (Set.finite_range _).bddAbove j

theorem row_le_normInf {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    ∑ j, |M i j| ≤ normInf M :=
  le_ciSup (f := fun i => ∑ j, |M i j|) (Set.finite_range _).bddAbove i

theorem norm1_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : norm1 Mᵀ = normInf M := by
  unfold norm1 normInf; simp [Matrix.transpose_apply]

theorem normInf_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : normInf Mᵀ = norm1 M := by
  unfold norm1 normInf; simp [Matrix.transpose_apply]

/-- Schur test, squared form: `∥Mx∥² ≤ ∥M∥₁ ∥M∥∞ ∥x∥²`. -/
theorem mulVec_sq_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    ∑ i, (M *ᵥ x) i ^ 2 ≤ norm1 M * normInf M * ∑ j, x j ^ 2 := by
  have hrow : ∀ i, (M *ᵥ x) i ^ 2 ≤ normInf M * ∑ j, |M i j| * x j ^ 2 := by
    intro i
    have h1 : |(M *ᵥ x) i| ≤ ∑ j, |M i j| * |x j| := by
      simp only [Matrix.mulVec, dotProduct]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      simp [abs_mul]
    have h2 : (∑ j, |M i j| * |x j|) ^ 2 ≤ (∑ j, |M i j|) * ∑ j, |M i j| * x j ^ 2 := by
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => Real.sqrt |M i j|)
        (fun j => Real.sqrt |M i j| * |x j|)
      have e1 : ∀ j, Real.sqrt |M i j| * (Real.sqrt |M i j| * |x j|) = |M i j| * |x j| := by
        intro j; rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
      have e2 : ∀ j, Real.sqrt |M i j| ^ 2 = |M i j| := fun j => Real.sq_sqrt (abs_nonneg _)
      have e3 : ∀ j, (Real.sqrt |M i j| * |x j|) ^ 2 = |M i j| * x j ^ 2 := by
        intro j; rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
      simp only [e1, e2, e3] at this
      exact this
    have h3 : 0 ≤ ∑ j, |M i j| * x j ^ 2 := Finset.sum_nonneg fun j _ => by positivity
    calc (M *ᵥ x) i ^ 2 = |(M *ᵥ x) i| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ j, |M i j| * |x j|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ ≤ (∑ j, |M i j|) * ∑ j, |M i j| * x j ^ 2 := h2
      _ ≤ normInf M * ∑ j, |M i j| * x j ^ 2 := mul_le_mul_of_nonneg_right (row_le_normInf M i) h3
  calc ∑ i, (M *ᵥ x) i ^ 2 ≤ ∑ i, normInf M * ∑ j, |M i j| * x j ^ 2 := Finset.sum_le_sum fun i _ => hrow i
    _ = normInf M * ∑ j, (∑ i, |M i j|) * x j ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
        refine Finset.sum_congr rfl fun j _ => ?_; rw [Finset.sum_mul]
    _ ≤ normInf M * ∑ j, norm1 M * x j ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (normInf_nonneg M)
        exact mul_le_mul_of_nonneg_right (col_le_norm1 M j) (sq_nonneg _)
    _ = norm1 M * normInf M * ∑ j, x j ^ 2 := by rw [← Finset.mul_sum]; ring

/-- Schur test: `∥Mx∥ ≤ √(∥M∥₁ ∥M∥∞) ∥x∥` (Euclidean norms). -/
theorem nrm_mulVec_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    nrm (M *ᵥ x) ≤ Real.sqrt (norm1 M * normInf M) * nrm x := by
  unfold nrm
  rw [← Real.sqrt_mul (mul_nonneg (norm1_nonneg M) (normInf_nonneg M))]
  exact Real.sqrt_le_sqrt (mulVec_sq_le M x)

/-- Contraction form: `∥M∥₁ ≤ 1`, `∥M∥∞ ≤ 1` give `∥Mx∥ ≤ ∥x∥`. -/
theorem nrm_mulVec_le_of {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (h1 : norm1 M ≤ 1)
    (hinf : normInf M ≤ 1) (x : Fin n → ℝ) : nrm (M *ᵥ x) ≤ nrm x := by
  refine (nrm_mulVec_le M x).trans ?_
  have hs : Real.sqrt (norm1 M * normInf M) ≤ 1 := by
    rw [Real.sqrt_le_one]
    exact mul_le_one₀ h1 (normInf_nonneg M) hinf
  have : 0 ≤ nrm x := Real.sqrt_nonneg _
  nlinarith

/-- Squared contraction form. -/
theorem sum_sq_mulVec_le_of {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (h1 : norm1 M ≤ 1)
    (hinf : normInf M ≤ 1) (x : Fin n → ℝ) : ∑ i, (M *ᵥ x) i ^ 2 ≤ ∑ j, x j ^ 2 := by
  refine (mulVec_sq_le M x).trans ?_
  have : norm1 M * normInf M ≤ 1 := mul_le_one₀ h1 (normInf_nonneg M) hinf
  have h0 : 0 ≤ ∑ j, x j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith

end CoupledMinMaxHardness.EX

open CoupledMinMaxHardness CoupledMinMaxHardness.EX in
theorem solution {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    norm2 M ≤ Real.sqrt (norm1 M * normInf M) ∧
    (norm1 M ≤ 1 → normInf M ≤ 1 →
      (∀ x : Fin n → ℝ, nrm (M *ᵥ x) ≤ nrm x) ∧ ∀ x : Fin m → ℝ, nrm (Mᵀ *ᵥ x) ≤ nrm x) := by
  refine ⟨?_, fun h1 hinf => ⟨nrm_mulVec_le_of M h1 hinf, fun x => ?_⟩⟩
  · unfold norm2
    refine Real.sSup_le ?_ (Real.sqrt_nonneg _)
    rintro _ ⟨x, hx, rfl⟩
    have := nrm_mulVec_le M x
    rw [Set.mem_setOf_eq.mp hx, mul_one] at this
    exact this
  · refine nrm_mulVec_le_of Mᵀ ?_ ?_ x
    · rw [norm1_transpose]; exact hinf
    · rw [normInf_transpose]; exact h1
