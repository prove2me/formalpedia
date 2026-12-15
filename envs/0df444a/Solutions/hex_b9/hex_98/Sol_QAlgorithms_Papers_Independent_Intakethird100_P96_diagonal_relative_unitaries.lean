-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P96.diagonal_relative_unitaries
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:45:56.78554+00:00
-- url     : https://prove2.me/submissions/2e6ed219-eb62-4e28-b3af-fa48ed405fe1

import Definitions.hex_39.hex_08.Def_QAlgorithms_Papers_Independent_Intakethird100_P96

noncomputable section

open scoped TensorProduct Kronecker BigOperators
open QAlgorithms.Papers.Independent.Intakethird100.P96
open QAlgorithms.Papers.Independent.Information100.P26 (Mat)

theorem p96_entry_eq (d : ℕ) (X Y : Fin d → Mat d)
    (h : (∑ i : Fin d, ∑ j : Fin d,
        ((X i ⊗ₖ coordinateProjection i) * (coordinateProjection j ⊗ₖ Y j) -
          (coordinateProjection j ⊗ₖ Y j) * (X i ⊗ₖ coordinateProjection i))) = 0)
    (a b c e : Fin d) : X b a c * Y c b e = X e a c * Y a b e := by
  have := congrFun (congrFun h (a, b)) (c, e)
  simp only [← Matrix.mul_kronecker_mul, coordinateProjection, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Matrix.sum_apply, Matrix.sub_apply, Matrix.kroneckerMap_apply,
    Matrix.zero_apply] at this
  simp [Finset.sum_sub_distrib, ite_mul, mul_ite] at this
  linear_combination this

-- if for all B: (W k* B W k)_jj = (W z* B W z)_jj then (W z * W k) i j = 0 for i ≠ j
theorem p96_offdiag_zero (d : ℕ) (Wz Wk : Matrix.unitaryGroup (Fin d) ℂ) (i j : Fin d) (hij : i ≠ j)
    (h : (star (Wk : Mat d) * ((Wz : Mat d) * Matrix.single i i 1 * star (Wz : Mat d)) * (Wk : Mat d) : Mat d) j j
      = (star (Wz : Mat d) * ((Wz : Mat d) * Matrix.single i i 1 * star (Wz : Mat d)) * (Wz : Mat d) : Mat d) j j) :
    (star (Wz : Mat d) * (Wk : Mat d)) i j = 0 := by
  have hz : star (Wz : Mat d) * (Wz : Mat d) = 1 := Matrix.UnitaryGroup.star_mul_self Wz
  have e1 : star (Wz : Mat d) * ((Wz : Mat d) * Matrix.single i i 1 * star (Wz : Mat d)) * (Wz : Mat d)
      = Matrix.single i i 1 := by
    rw [← mul_assoc, ← mul_assoc, hz, one_mul, mul_assoc, hz, mul_one]
  have e2 : star (Wk : Mat d) * ((Wz : Mat d) * Matrix.single i i 1 * star (Wz : Mat d)) * (Wk : Mat d)
      = star (star (Wz : Mat d) * (Wk : Mat d)) * Matrix.single i i 1 * (star (Wz : Mat d) * (Wk : Mat d)) := by
    simp [star_mul, mul_assoc]
  rw [e1, e2] at h
  set M := star (Wz : Mat d) * (Wk : Mat d)
  simp [Matrix.mul_apply, Matrix.single, Matrix.star_apply, ite_and, hij,
    Finset.sum_ite_eq, Finset.sum_ite_eq'] at h
  exact h

theorem p96_conj_cancel (d : ℕ) (W : Matrix.unitaryGroup (Fin d) ℂ) (E : Mat d) :
    star (W : Mat d) * ((W : Mat d) * E * star (W : Mat d)) * (W : Mat d) = E := by
  have hz : star (W : Mat d) * (W : Mat d) = 1 := Matrix.UnitaryGroup.star_mul_self W
  rw [← mul_assoc, ← mul_assoc, hz, one_mul, mul_assoc, hz, mul_one]

theorem solution (d : ℕ) (hd : 2 ≤ d)
    (U V : Fin d → Matrix.unitaryGroup (Fin d) ℂ)
    (hcomm : ∀ A B : Mat d,
      (∑ i : Fin d, ∑ j : Fin d,
        (((star (U i : Mat d) * A * (U i : Mat d)) ⊗ₖ coordinateProjection i) *
            (coordinateProjection j ⊗ₖ (star (V j : Mat d) * B * (V j : Mat d))) -
          (coordinateProjection j ⊗ₖ (star (V j : Mat d) * B * (V j : Mat d))) *
            ((star (U i : Mat d) * A * (U i : Mat d)) ⊗ₖ coordinateProjection i))) = 0) :
    ∃ Ubase Vbase : Matrix.unitaryGroup (Fin d) ℂ,
      ∀ k : Fin d, ∀ i j : Fin d, i ≠ j →
        (star (Ubase : Mat d) * (U k : Mat d)) i j = 0 ∧
        (star (Vbase : Mat d) * (V k : Mat d)) i j = 0 := by
  let z : Fin d := ⟨0, by omega⟩
  have H : ∀ A B : Mat d, ∀ a b c e : Fin d,
      (star (U b : Mat d) * A * (U b : Mat d)) a c * (star (V c : Mat d) * B * (V c : Mat d)) b e =
      (star (U e : Mat d) * A * (U e : Mat d)) a c * (star (V a : Mat d) * B * (V a : Mat d)) b e :=
    fun A B => p96_entry_eq d (fun i => star (U i : Mat d) * A * (U i : Mat d))
      (fun j => star (V j : Mat d) * B * (V j : Mat d)) (hcomm A B)
  refine ⟨U z, V z, fun k i j hij => ⟨?_, ?_⟩⟩
  · apply p96_offdiag_zero d (U z) (U k) i j hij
    have := H ((U z : Mat d) * Matrix.single i i 1 * star (U z : Mat d))
      ((V j : Mat d) * Matrix.single k z 1 * star (V j : Mat d)) j k j z
    rw [p96_conj_cancel] at this
    simpa [Matrix.single] using this
  · apply p96_offdiag_zero d (V z) (V k) i j hij
    have := H ((U j : Mat d) * Matrix.single z k 1 * star (U j : Mat d))
      ((V z : Mat d) * Matrix.single i i 1 * star (V z : Mat d)) z j k j
    rw [p96_conj_cancel] at this
    simpa [Matrix.single] using this

end
