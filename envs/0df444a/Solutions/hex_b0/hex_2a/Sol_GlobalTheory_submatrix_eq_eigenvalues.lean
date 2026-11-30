-- Prove2me | solution 1 for GlobalTheory.submatrix_eq_eigenvalues
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:58:37.683107+00:00
-- url     : https://prove2.me/submissions/7476f019-9a89-4bd6-9946-93227895e202

import Mathlib
import Definitions.hex_e0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_L2OpNormConjTransposeExpMulSignMulExpSubLe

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
namespace GlobalTheory
theorem _root_.solution {A : Matrix n n ℂ} (hA : A.IsHermitian) (e : m → n) :
    ∃ Q : Matrix n m ℂ,
      A.submatrix e e = Qᴴ * diagonal (fun k => (hA.eigenvalues k : ℂ)) * Q := by
  refine ⟨(star (hA.eigenvectorUnitary : Matrix n n ℂ)).submatrix id e, ?_⟩
  conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
  rw [submatrix_mul _ _ e id e Function.bijective_id,
    submatrix_mul _ _ e id id Function.bijective_id]
  simp [star_eq_conjTranspose, Function.comp_def]
end GlobalTheory
