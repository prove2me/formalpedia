-- Prove2me | solution 1 for P2M_UpperTheory_Reformulated_B_AntidiagonalTranspose_aux9__75b59734f5c9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T21:32:54.971156+00:00
-- url     : https://prove2.me/submissions/b9e55a16-3298-475c-a1ab-b0045233123f

import Theorems.hex_6b.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_AntidiagonalTranspose_aux2__b247e97a228d
import Mathlib
import Definitions.hex_cb.hex_c3.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AntidiagonalTranspose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
private theorem UpperTheory.Reformulated.B.AntidiagonalTranspose.Jgl_mul_self.{u_1} {R : Type u_1} [CommRing R] (m : ℕ) :
    UpperTheory.Reformulated.B.AntidiagonalTranspose.Jgl R m * UpperTheory.Reformulated.B.AntidiagonalTranspose.Jgl R m = 1 :=
  Units.ext (_root_.P2M_UpperTheory_Reformulated_B_AntidiagonalTranspose_aux2__b247e97a228d m)

private theorem UpperTheory.Reformulated.B.AntidiagonalTranspose.trInv_mul.{u_1} {n : Type} [Fintype n] [DecidableEq n] {R : Type u_1}
    [CommRing R] (g h : GL n R) :
    UpperTheory.Reformulated.B.AntidiagonalTranspose.trInv (g * h) = UpperTheory.Reformulated.B.AntidiagonalTranspose.trInv g * UpperTheory.Reformulated.B.AntidiagonalTranspose.trInv h := by
  apply Units.ext
  change (((g * h)⁻¹ : GL n R) : Matrix n n R).transpose =
    (↑g⁻¹ : Matrix n n R).transpose * (↑h⁻¹ : Matrix n n R).transpose
  rw [mul_inv_rev, Units.val_mul, Matrix.transpose_mul]

set_option autoImplicit false

namespace UpperTheory.Reformulated.B.AntidiagonalTranspose.aux9
theorem _root_.solution.{u_1} :
    ∀ {m : ℕ} {R : Type u_1} [inst : CommRing R] (g h : GL (Fin m) R),
      UpperTheory.Reformulated.B.AntidiagonalTranspose.theta (g * h) = UpperTheory.Reformulated.B.AntidiagonalTranspose.theta g * UpperTheory.Reformulated.B.AntidiagonalTranspose.theta h := by
  intro m R _ g h
  have hJ := UpperTheory.Reformulated.B.AntidiagonalTranspose.Jgl_mul_self (R := R) m
  simp only [UpperTheory.Reformulated.B.AntidiagonalTranspose.theta, UpperTheory.Reformulated.B.AntidiagonalTranspose.trInv_mul]
  calc _ = UpperTheory.Reformulated.B.AntidiagonalTranspose.Jgl R m * UpperTheory.Reformulated.B.AntidiagonalTranspose.trInv g * 1 * UpperTheory.Reformulated.B.AntidiagonalTranspose.trInv h *
        UpperTheory.Reformulated.B.AntidiagonalTranspose.Jgl R m := by simp only [mul_one, mul_assoc]
    _ = _ := by rw [← hJ]; simp only [mul_assoc]
end UpperTheory.Reformulated.B.AntidiagonalTranspose.aux9
