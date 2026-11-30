-- Prove2me | solution 1 for GlobalTheory.FlagPoly.DiscLin.rootProd_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:57:35.50842+00:00
-- url     : https://prove2.me/submissions/1e843642-aa24-451e-a7da-3bd452fef316

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_d9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntisymmetricDiscriminantInvariant
import Theorems.hex_c8.hex_d4.Thm_GlobalTheory_FlagPoly_DiscLin_rootProd_eq_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagPoly GlobalTheory.FlagPoly.DiscLin
namespace GlobalTheory.FlagPoly.DiscLin
theorem _root_.solution {R : Type*} [CommRing R] {N : ℕ} (v : Fin N → R) (a b : Fin N) (hab : a ≠ b) :
    (∏ c : Fin N, ∏ d : Fin N, if c < d then v (Equiv.swap a b c) - v (Equiv.swap a b d) else 1) =
      -(∏ c : Fin N, ∏ d : Fin N, if c < d then v c - v d else 1) := by
  rw [rootProd_eq_det (fun c => v (Equiv.swap a b c)), rootProd_eq_det v]
  have h : Matrix.vandermonde (fun i => -v (Equiv.swap a b i)) =
      (Matrix.vandermonde (fun i => -v i)).submatrix (Equiv.swap a b) id := by
    ext i k; simp [Matrix.vandermonde_apply]
  rw [h, Matrix.det_permute, Equiv.Perm.sign_swap hab]
  simp
end GlobalTheory.FlagPoly.DiscLin
