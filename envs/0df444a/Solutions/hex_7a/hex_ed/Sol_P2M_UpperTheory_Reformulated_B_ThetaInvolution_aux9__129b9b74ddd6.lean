-- Prove2me | solution 1 for P2M_UpperTheory_Reformulated_B_ThetaInvolution_aux9__129b9b74ddd6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T20:31:18.262158+00:00
-- url     : https://prove2.me/submissions/e2e9fd7e-63a2-454e-8b05-0d8c4f8bc8be

import Theorems.hex_33.hex_ec.Thm_P2M_UpperTheory_Reformulated_B_ThetaInvolution_aux2__d8379a124b6f
import Mathlib
import Definitions.hex_b3.hex_d3.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ThetaInvolution

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
private theorem UpperTheory.Reformulated.B.ThetaInvolution.Jgl_mul_self.{u_1} (R : Type u_1) [CommRing R] (m : ℕ) :
    UpperTheory.Reformulated.B.ThetaInvolution.Jgl R m * UpperTheory.Reformulated.B.ThetaInvolution.Jgl R m = 1 :=
  Units.ext (_root_.P2M_UpperTheory_Reformulated_B_ThetaInvolution_aux2__d8379a124b6f m)

private theorem UpperTheory.Reformulated.B.ThetaInvolution.trInv_mul.{u_1} {n : Type} [Fintype n] [DecidableEq n] {R : Type u_1}
    [CommRing R] (g h : GL n R) :
    UpperTheory.Reformulated.B.ThetaInvolution.trInv (g * h) = UpperTheory.Reformulated.B.ThetaInvolution.trInv g * UpperTheory.Reformulated.B.ThetaInvolution.trInv h := by
  apply Units.ext
  change (((g * h)⁻¹ : GL n R) : Matrix n n R).transpose =
    ((g⁻¹ : GL n R) : Matrix n n R).transpose * ((h⁻¹ : GL n R) : Matrix n n R).transpose
  rw [mul_inv_rev, Units.val_mul, Matrix.transpose_mul]

set_option autoImplicit false

namespace UpperTheory.Reformulated.B.ThetaInvolution.aux9
theorem _root_.solution.{u_1} :
    ∀ {m : ℕ} {R : Type u_1} [inst : CommRing R] (g h : GL (Fin m) R),
      UpperTheory.Reformulated.B.ThetaInvolution.theta (g * h) = UpperTheory.Reformulated.B.ThetaInvolution.theta g * UpperTheory.Reformulated.B.ThetaInvolution.theta h := by
  intro m R _ g h
  have hJ := UpperTheory.Reformulated.B.ThetaInvolution.Jgl_mul_self R m
  simp only [UpperTheory.Reformulated.B.ThetaInvolution.theta, UpperTheory.Reformulated.B.ThetaInvolution.trInv_mul]
  calc _ = UpperTheory.Reformulated.B.ThetaInvolution.Jgl R m * UpperTheory.Reformulated.B.ThetaInvolution.trInv g * 1 * UpperTheory.Reformulated.B.ThetaInvolution.trInv h *
        UpperTheory.Reformulated.B.ThetaInvolution.Jgl R m := by rw [mul_one]; simp only [mul_assoc]
    _ = _ := by rw [← hJ]; simp only [mul_assoc]
end UpperTheory.Reformulated.B.ThetaInvolution.aux9
