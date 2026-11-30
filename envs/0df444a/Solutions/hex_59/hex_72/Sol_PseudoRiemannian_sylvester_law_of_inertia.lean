-- Prove2me | solution 1 for PseudoRiemannian.sylvester_law_of_inertia
-- status  : ACCEPTED   (prove)
-- author  : @세리나
-- created : 2026-11-28T06:20:21.36052+00:00
-- url     : https://prove2.me/submissions/20cd4285-2743-4cb1-aea9-6827da9ef0e9

import Mathlib
import Definitions.hex_2b.hex_8f.Def_PseudoRiemannian

open PseudoRiemannian Matrix
open scoped ContDiff

set_option autoImplicit false

theorem solution {n : ℕ} {g : Spc n → Matrix (Fin n) (Fin n) ℝ}
    {x : Spc n} (_hsymm : ∀ i j, g x i j = g x j i)
    {B C : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B.det) (hC : IsUnit C.det)
    {s s' : Fin n → ℝ} (h1 : Bᵀ * g x * B = Matrix.diagonal s)
    (h2 : Cᵀ * g x * C = Matrix.diagonal s')
    (_hs : IsSignVec s) (_hs' : IsSignVec s') :
    negCount s = negCount s' := by
  -- Invariance holds for any diagonal weights under an invertible congruence.
  classical
  let Q : QuadraticForm ℝ (Spc n) := (g x).toQuadraticForm'
  have compare (D : Matrix (Fin n) (Fin n) ℝ) (hD : IsUnit D.det) (w : Fin n → ℝ)
      (hw : Dᵀ * g x * D = Matrix.diagonal w) : sigNeg Q = negCount w := by
    have hunit : IsUnit D := (Matrix.isUnit_iff_isUnit_det D).mpr hD
    let e : Spc n ≃ₗ[ℝ] Spc n :=
      LinearEquiv.ofBijective D.mulVecLin
        ⟨Matrix.mulVec_injective_iff_isUnit.mpr hunit,
          Matrix.mulVec_surjective_iff_isUnit.mpr hunit⟩
    let iso : (QuadraticMap.weightedSumSquares ℝ w).IsometryEquiv Q :=
      { toLinearEquiv := e
        map_app' := fun v => by
          change (g x).toQuadraticForm' (D *ᵥ v) = QuadraticMap.weightedSumSquares ℝ w v
          rw [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
            Matrix.toLinearMap₂'_apply']
          calc
            (D *ᵥ v) ⬝ᵥ ((g x) *ᵥ (D *ᵥ v)) =
                v ⬝ᵥ (Dᵀ *ᵥ ((g x) *ᵥ (D *ᵥ v))) := by
              rw [Matrix.dotProduct_mulVec v Dᵀ ((g x) *ᵥ (D *ᵥ v)), Matrix.vecMul_transpose]
            _ = v ⬝ᵥ ((Dᵀ * g x * D) *ᵥ v) := by
              rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
            _ = QuadraticMap.weightedSumSquares ℝ w v := by
              simp [hw, dotProduct, Matrix.mulVec_diagonal, mul_left_comm] }
    rw [QuadraticForm.sigNeg_of_equiv_weightedSumSquares ⟨iso.symm⟩]
    rw [Set.ncard_eq_toFinset_card]
    unfold negCount
    congr 1
    ext i
    simp
  exact (compare B hB s h1).symm.trans (compare C hC s' h2)
