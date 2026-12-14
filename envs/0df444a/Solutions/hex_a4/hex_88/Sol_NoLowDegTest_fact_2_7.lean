-- Prove2me | solution 1 for NoLowDegTest.fact_2_7
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T06:36:14.524586+00:00
-- url     : https://prove2.me/submissions/0ec3e4db-0e02-42c7-93ab-95c51dcb040a

import Mathlib
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic

set_option autoImplicit false

open Matrix ComplexOrder

open NoLowDegTest

namespace P2M_a4885566

lemma omegaPow_eq_std (q : ℕ) [NeZero q] (a : ZMod q) : omegaPow q a = ZMod.stdAddChar a := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  unfold omegaPow
  congr 1
  ring

lemma omegaPow_neg (q : ℕ) [NeZero q] (a : ZMod q) : omegaPow q (-a) = star (omegaPow q a) := by
  rw [omegaPow_eq_std, omegaPow_eq_std, AddChar.map_neg_eq_conj]
  rfl

end P2M_a4885566

open P2M_a4885566 in
theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [Fact q.Prime]
    (V : Submodule (ZMod q) (ι → ZMod q)) (t : ℕ) :
    rho V t = dephase V t (proj (tensorPow (plusState ι) t)) := by
  have h : ∀ v : ι → ZMod q, proj (tensorPow (phaseState v) t) =
      Zt v t * proj (tensorPow (plusState ι) t) * Zt (-v) t := by
    intro v
    ext a b
    simp only [proj, Zt, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.vecMulVec_apply,
      Pi.star_apply, tensorPow, phaseState, plusState, Pi.neg_apply, omegaPow_neg, star_prod,
      star_mul', Finset.prod_mul_distrib]
    ring
  unfold rho dephase
  simp only [h]
  congr 1
  exact Finset.sum_congr (by congr 1; exact Subsingleton.elim _ _) (fun _ _ => rfl)
