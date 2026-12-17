-- Prove2me | solution 1 for Sublemma.MO.mo_278981
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T02:44:52.836867+00:00
-- url     : https://prove2.me/submissions/377e60b5-28ab-4e9e-83f7-8f3cadea6747

import Mathlib
import Definitions.hex_6a.hex_b9.Def_Sublemma_Rem_mo_278981

set_option autoImplicit false

open Problem

namespace Problem

open Matrix

/-- block form: det [[A,-B],[B,A]] = |det (A+iB)|^2 -/
lemma det_block (m : ℕ) (H : Matrix (Fin m) (Fin m) ℂ) :
    (algebraMap ℝ ℂ (fromBlocks (H.map Complex.re) (-(H.map Complex.im)) (H.map Complex.im)
        (H.map Complex.re)).det) = H.det * (H.map (starRingEnd ℂ)).det := by
  set A : Matrix (Fin m) (Fin m) ℝ := H.map Complex.re with hA
  set B : Matrix (Fin m) (Fin m) ℝ := H.map Complex.im with hB
  set R : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ := fromBlocks A (-B) B A with hR
  have hAB : H = A.map (algebraMap ℝ ℂ) + Complex.I • B.map (algebraMap ℝ ℂ) := by
    ext j k
    simp [hA, hB, mul_comm, Complex.re_add_im]
    rw [mul_comm]; exact (Complex.re_add_im _).symm
  have hAB' : H.map (starRingEnd ℂ) = A.map (algebraMap ℝ ℂ) - Complex.I • B.map (algebraMap ℝ ℂ) := by
    ext j k
    simp [hA, hB, Complex.conj_re, Complex.conj_im]
    apply Complex.ext <;> simp
  let P : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ :=
    fromBlocks 1 1 (-Complex.I • 1) (Complex.I • 1)
  have hP : P.det = (2 * Complex.I) ^ m := by
    unfold P
    rw [det_fromBlocks_one₁₁]
    have : (Complex.I • (1 : Matrix (Fin m) (Fin m) ℂ)) - (-Complex.I • 1) * 1
        = (2 * Complex.I) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
      simp [two_mul, add_smul]
    rw [this, det_smul]; simp
  have hP0 : P.det ≠ 0 := by
    rw [hP]; exact pow_ne_zero _ (by simp)
  have key : R.map (algebraMap ℝ ℂ) * P
      = P * fromBlocks (A.map (algebraMap ℝ ℂ) + Complex.I • B.map (algebraMap ℝ ℂ)) 0 0
        (A.map (algebraMap ℝ ℂ) - Complex.I • B.map (algebraMap ℝ ℂ)) := by
    unfold P
    rw [hR, fromBlocks_map]
    simp only [fromBlocks_multiply, Matrix.map_neg, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    ext (i | i) (j | j) <;> simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply] <;> ring_nf <;> simp only [Complex.I_sq] <;> ring_nf
  have h2 := congrArg det key
  rw [← hAB, ← hAB'] at h2
  rw [det_mul, det_mul, det_fromBlocks_zero₂₁, mul_comm P.det] at h2
  have h3 := mul_right_cancel₀ hP0 h2
  have h4 : (R.map (algebraMap ℝ ℂ)).det = algebraMap ℝ ℂ R.det := by
    exact (RingHom.map_det (algebraMap ℝ ℂ) R).symm
  rw [← h4]; exact h3

/-- the reindexing of `Fin m × Fin 2` as `Fin m ⊕ Fin m` -/
def e (m : ℕ) : Fin m × Fin 2 ≃ Fin m ⊕ Fin m :=
  (Equiv.prodComm _ _).trans ((Equiv.prodCongr finTwoEquiv (Equiv.refl _)).trans
    (Equiv.boolProdEquivSum _))

lemma Hreal_eq (m : ℕ) (H : Matrix (Fin m) (Fin m) ℂ) :
    Hreal H = (fromBlocks (H.map Complex.re) (-(H.map Complex.im)) (H.map Complex.im)
        (H.map Complex.re)).submatrix (e m) (e m) := by
  ext ⟨j, a⟩ ⟨k, b⟩
  fin_cases a <;> fin_cases b <;> simp [Hreal, e, Equiv.boolProdEquivSum, finTwoEquiv]

end Problem

open Problem in
theorem solution : ∀ (m : ℕ) (H : Matrix (Fin m) (Fin m) ℂ), H.IsHermitian →
    H.det.im = 0 ∧ (Hreal H).det = (H.det.re) ^ 2 := by
  intro m H hH
  have hd : (H.map (starRingEnd ℂ)).det = star H.det := by
    rw [← Matrix.det_conjTranspose, ← Matrix.det_transpose (H.map (starRingEnd ℂ))]
    congr 1
  have hs : star H.det = H.det := by
    have := Matrix.det_conjTranspose H
    rw [hH.eq] at this
    exact this.symm
  have him : H.det.im = 0 := by
    have := congrArg Complex.im hs
    simp at this
    linarith
  refine ⟨him, ?_⟩
  have hb := Problem.det_block m H
  rw [hd, hs] at hb
  have hr := congrArg Complex.re hb
  rw [Problem.Hreal_eq, Matrix.det_submatrix_equiv_self]
  simpa [Complex.mul_re, him, sq] using hr
