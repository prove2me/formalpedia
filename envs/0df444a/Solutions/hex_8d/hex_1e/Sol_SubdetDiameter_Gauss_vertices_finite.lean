-- Prove2me | solution 1 for SubdetDiameter.Gauss.vertices_finite
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:48:12.581224+00:00
-- url     : https://prove2.me/submissions/1e84408a-2170-4f06-bf64-3451c869b027

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_89.hex_1a.Def_SubdetDiameter_Polytope_model
import Theorems.hex_fe.hex_43.Thm_SubdetDiameter_Gauss_tight_basis
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory Matrix
theorem solution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℝ) :
    (Set.extremePoints ℝ (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b)).Finite := by
  classical
  set V := Set.extremePoints ℝ (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b) with hV
  have H : ∀ v, v ∈ V → ∃ r : Fin n → Fin m,
      (∀ k, ⟪SubdetDiameter.Polytope.rowVec A (r k), v⟫ = b (r k)) ∧
      (A.submatrix r id).det ≠ 0 := fun v hv => SubdetDiameter.Gauss.tight_basis A b v hv
  choose r hr using H
  let F : EuclideanSpace ℝ (Fin n) → Option (Fin n → Fin m) :=
    fun v => if h : v ∈ V then some (r v h) else none
  apply Set.Finite.of_finite_image (f := F) (Set.toFinite _)
  intro v hv w hw hFvw
  simp only [F, dif_pos hv, dif_pos hw, Option.some.injEq] at hFvw
  set s := r v hv
  have hdet : (A.submatrix s id).det ≠ 0 := (hr v hv).2
  have hdetR : ((A.submatrix s id).map (fun x : ℤ => (x : ℝ))).det ≠ 0 := by
    rw [← Int.cast_det]; exact_mod_cast hdet
  have hmul : ((A.submatrix s id).map (fun x : ℤ => (x : ℝ))) *ᵥ (WithLp.ofLp (v - w)) = 0 := by
    funext k
    have h1 := (hr v hv).1 k
    have h2 := (hr w hw).1 k
    rw [← hFvw] at h2
    have h3 : ⟪SubdetDiameter.Polytope.rowVec A (s k), v - w⟫ = 0 := by
      rw [inner_sub_right, h1, h2, sub_self]
    rw [Pi.zero_apply, ← h3]
    simp [Matrix.mulVec, dotProduct, PiLp.inner_apply, SubdetDiameter.Polytope.rowVec, mul_comm]
  have := Matrix.eq_zero_of_mulVec_eq_zero hdetR hmul
  have h4 : v - w = 0 := by
    have : WithLp.ofLp (v - w) = WithLp.ofLp (0 : EuclideanSpace ℝ (Fin n)) := by simpa using this
    exact WithLp.ofLp_injective 2 this
  exact sub_eq_zero.1 h4
