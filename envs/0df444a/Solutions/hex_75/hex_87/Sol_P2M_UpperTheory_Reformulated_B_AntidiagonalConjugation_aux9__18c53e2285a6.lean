-- Prove2me | solution 1 for P2M_UpperTheory_Reformulated_B_AntidiagonalConjugation_aux9__18c53e2285a6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T21:31:07.949215+00:00
-- url     : https://prove2.me/submissions/45bf2637-825c-4eae-88b4-41daf4c97ed8

import Theorems.hex_e8.hex_86.Thm_P2M_UpperTheory_Reformulated_B_AntidiagonalConjugation_aux2__fddd32d2486a
import Mathlib
import Definitions.hex_a5.hex_c9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AntidiagonalConjugation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
private theorem UpperTheory.Reformulated.B.AntidiagonalConjugation.Jgl_mul_self {R : Type*} [CommRing R] (m : ℕ) :
    UpperTheory.Reformulated.B.AntidiagonalConjugation.Jgl R m * UpperTheory.Reformulated.B.AntidiagonalConjugation.Jgl R m = 1 :=
  Units.ext (_root_.P2M_UpperTheory_Reformulated_B_AntidiagonalConjugation_aux2__fddd32d2486a m)
private theorem UpperTheory.Reformulated.B.AntidiagonalConjugation.trInv_mul {n : Type} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (g h : GL n R) :
    UpperTheory.Reformulated.B.AntidiagonalConjugation.trInv (g * h) = UpperTheory.Reformulated.B.AntidiagonalConjugation.trInv g * UpperTheory.Reformulated.B.AntidiagonalConjugation.trInv h := by
  apply Units.ext
  change (↑(g * h)⁻¹ : Matrix n n R).transpose =
    (↑g⁻¹ : Matrix n n R).transpose * (↑h⁻¹ : Matrix n n R).transpose
  rw [mul_inv_rev, Units.val_mul, Matrix.transpose_mul]
end

set_option autoImplicit false

namespace UpperTheory.Reformulated.B.AntidiagonalConjugation.aux9
theorem _root_.solution.{u_1} :
    ∀ {m : ℕ} {R : Type u_1} [inst : CommRing R] (g h : GL (Fin m) R),
      UpperTheory.Reformulated.B.AntidiagonalConjugation.theta (g * h) = UpperTheory.Reformulated.B.AntidiagonalConjugation.theta g * UpperTheory.Reformulated.B.AntidiagonalConjugation.theta h := by
  intro m R _ g h
  simp only [UpperTheory.Reformulated.B.AntidiagonalConjugation.theta, UpperTheory.Reformulated.B.AntidiagonalConjugation.trInv_mul, mul_assoc]
  rw [← mul_assoc (UpperTheory.Reformulated.B.AntidiagonalConjugation.Jgl R m) (UpperTheory.Reformulated.B.AntidiagonalConjugation.Jgl R m), UpperTheory.Reformulated.B.AntidiagonalConjugation.Jgl_mul_self, one_mul]
end UpperTheory.Reformulated.B.AntidiagonalConjugation.aux9
