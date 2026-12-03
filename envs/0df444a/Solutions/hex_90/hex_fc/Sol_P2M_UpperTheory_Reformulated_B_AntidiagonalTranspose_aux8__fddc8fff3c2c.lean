-- Prove2me | solution 1 for P2M_UpperTheory_Reformulated_B_AntidiagonalTranspose_aux8__fddc8fff3c2c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T21:32:52.516642+00:00
-- url     : https://prove2.me/submissions/86f55ddf-7834-417e-bae3-546b8822eb05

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
private theorem UpperTheory.Reformulated.B.AntidiagonalTranspose.Jmat_transpose.{u_1} {R : Type u_1} [CommRing R] (m : ℕ) :
    (UpperTheory.Reformulated.B.AntidiagonalTranspose.Jmat R m).transpose = UpperTheory.Reformulated.B.AntidiagonalTranspose.Jmat R m := by
  ext i j
  simp only [Matrix.transpose_apply, UpperTheory.Reformulated.B.AntidiagonalTranspose.Jmat]
  have : (i = j.rev) ↔ (j = i.rev) := by
    constructor
    · rintro rfl; simp
    · rintro rfl; simp
  simp [this]

private theorem UpperTheory.Reformulated.B.AntidiagonalTranspose.Jgl_mul_self.{u_1} {R : Type u_1} [CommRing R] (m : ℕ) :
    UpperTheory.Reformulated.B.AntidiagonalTranspose.Jgl R m * UpperTheory.Reformulated.B.AntidiagonalTranspose.Jgl R m = 1 :=
  Units.ext (_root_.P2M_UpperTheory_Reformulated_B_AntidiagonalTranspose_aux2__b247e97a228d m)

private theorem UpperTheory.Reformulated.B.AntidiagonalTranspose.Jgl_inv.{u_1} {R : Type u_1} [CommRing R] (m : ℕ) :
    (UpperTheory.Reformulated.B.AntidiagonalTranspose.Jgl R m)⁻¹ = UpperTheory.Reformulated.B.AntidiagonalTranspose.Jgl R m :=
  inv_eq_of_mul_eq_one_left (UpperTheory.Reformulated.B.AntidiagonalTranspose.Jgl_mul_self m)

private theorem UpperTheory.Reformulated.B.AntidiagonalTranspose.trInv_mul.{u_1} {n : Type} [Fintype n] [DecidableEq n] {R : Type u_1}
    [CommRing R] (g h : GL n R) :
    UpperTheory.Reformulated.B.AntidiagonalTranspose.trInv (g * h) = UpperTheory.Reformulated.B.AntidiagonalTranspose.trInv g * UpperTheory.Reformulated.B.AntidiagonalTranspose.trInv h := by
  apply Units.ext
  change (((g * h)⁻¹ : GL n R) : Matrix n n R).transpose =
    (↑g⁻¹ : Matrix n n R).transpose * (↑h⁻¹ : Matrix n n R).transpose
  rw [mul_inv_rev, Units.val_mul, Matrix.transpose_mul]

private theorem UpperTheory.Reformulated.B.AntidiagonalTranspose.trInv_trInv.{u_1} {n : Type} [Fintype n] [DecidableEq n] {R : Type u_1}
    [CommRing R] (g : GL n R) :
    UpperTheory.Reformulated.B.AntidiagonalTranspose.trInv (UpperTheory.Reformulated.B.AntidiagonalTranspose.trInv g) = g := by
  apply Units.ext
  change (↑(UpperTheory.Reformulated.B.AntidiagonalTranspose.trInv g)⁻¹ : Matrix n n R).transpose = ↑g
  change ((↑g : Matrix n n R).transpose).transpose = ↑g
  exact Matrix.transpose_transpose _

private theorem UpperTheory.Reformulated.B.AntidiagonalTranspose.trInv_Jgl.{u_1} {R : Type u_1} [CommRing R] (m : ℕ) :
    UpperTheory.Reformulated.B.AntidiagonalTranspose.trInv (UpperTheory.Reformulated.B.AntidiagonalTranspose.Jgl R m) = UpperTheory.Reformulated.B.AntidiagonalTranspose.Jgl R m := by
  apply Units.ext
  change (((UpperTheory.Reformulated.B.AntidiagonalTranspose.Jgl R m)⁻¹ : GL (Fin m) R) : Matrix (Fin m) (Fin m) R).transpose =
    UpperTheory.Reformulated.B.AntidiagonalTranspose.Jmat R m
  rw [UpperTheory.Reformulated.B.AntidiagonalTranspose.Jgl_inv]
  exact UpperTheory.Reformulated.B.AntidiagonalTranspose.Jmat_transpose m

set_option autoImplicit false

namespace UpperTheory.Reformulated.B.AntidiagonalTranspose.aux8
theorem _root_.solution.{u_1} :
    ∀ {m : ℕ} {R : Type u_1} [inst : CommRing R] (g : GL (Fin m) R), UpperTheory.Reformulated.B.AntidiagonalTranspose.theta (UpperTheory.Reformulated.B.AntidiagonalTranspose.theta g) = g := by
  intro m R _ g
  have hJ := UpperTheory.Reformulated.B.AntidiagonalTranspose.Jgl_mul_self (R := R) m
  simp only [UpperTheory.Reformulated.B.AntidiagonalTranspose.theta, UpperTheory.Reformulated.B.AntidiagonalTranspose.trInv_mul, UpperTheory.Reformulated.B.AntidiagonalTranspose.trInv_trInv,
    UpperTheory.Reformulated.B.AntidiagonalTranspose.trInv_Jgl]
  calc _ = (UpperTheory.Reformulated.B.AntidiagonalTranspose.Jgl R m * UpperTheory.Reformulated.B.AntidiagonalTranspose.Jgl R m) * g *
        (UpperTheory.Reformulated.B.AntidiagonalTranspose.Jgl R m * UpperTheory.Reformulated.B.AntidiagonalTranspose.Jgl R m) *
        (UpperTheory.Reformulated.B.AntidiagonalTranspose.Jgl R m * UpperTheory.Reformulated.B.AntidiagonalTranspose.Jgl R m) := by
        simp only [hJ, mul_one, one_mul]
        simp only [mul_assoc, hJ, mul_one]
        simp only [← mul_assoc, hJ, one_mul]
    _ = g := by simp [hJ]
end UpperTheory.Reformulated.B.AntidiagonalTranspose.aux8
