-- Prove2me | solution 2 for GlobalTheory.submatrix_eq_eigenvalues
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:25:08.996733+00:00
-- url     : https://prove2.me/submissions/5555e275-ccf8-4c9f-8f4f-1b47635f7685

import Definitions.hex_e0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_L2OpNormConjTransposeExpMulSignMulExpSubLe
import Mathlib
import Mathlib.Tactic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
open GlobalTheory
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
theorem _root_.solution {A : Matrix n n ℂ} (hA : A.IsHermitian) (e : m → n) :
    ∃ Q : Matrix n m ℂ,
      A.submatrix e e = Qᴴ * diagonal (fun k => (hA.eigenvalues k : ℂ)) * Q  := by
  classical
  set U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ) with hU
  have h : A = U * diagonal (fun k => (hA.eigenvalues k : ℂ)) * Uᴴ := by
    have := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  refine ⟨(Uᴴ).submatrix id e, ?_⟩
  have e1 : ((Uᴴ).submatrix id e)ᴴ = U.submatrix e id := by
    rw [conjTranspose_submatrix, conjTranspose_conjTranspose]
  rw [e1]
  conv_lhs => rw [h]
  rw [Matrix.submatrix_mul _ _ e id e Function.bijective_id, Matrix.submatrix_mul _ _ e id id Function.bijective_id, Matrix.submatrix_id_id]
