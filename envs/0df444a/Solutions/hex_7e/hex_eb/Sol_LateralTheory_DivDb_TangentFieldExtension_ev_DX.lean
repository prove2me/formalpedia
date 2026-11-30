-- Prove2me | solution 1 for LateralTheory.DivDb.TangentFieldExtension.ev_DX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:49:09.572884+00:00
-- url     : https://prove2.me/submissions/40196a17-8922-4472-8b40-db44dfb88aec

import Definitions.hex_be.hex_f1.Def_Development_EtaleCohomology_DivisorCycles_OpenCoset
import Definitions.hex_13.hex_10.Def_Development_EtaleCohomology_DivisorCycles_TangentFieldExtension

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.TangentFieldExtension
open LateralTheory.DivDb
variable {C : Type} [Field C] {N : ℕ}
namespace LateralTheory.DivDb.TangentFieldExtension
theorem _root_.solution (Y x : Mat C N) (f : MP C N) : ev x (DX Y f) = dAt f x (Y * x) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [dAt, ev, DX, MvPolynomial.derivation_C]
  | add f g hf hg =>
    rw [map_add, ev, map_add, ← ev, ← ev, hf, hg]
    simp only [dAt, map_add, ev, add_mul, Finset.sum_add_distrib]
  | mul_X f q hf =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    simp only [ev, map_add, map_mul] at hf ⊢
    rw [hf]
    simp only [DX, MvPolynomial.mkDerivation_X, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      dAt, ev, Derivation.leibniz, smul_eq_mul, map_add, map_mul, MvPolynomial.pderiv_X, add_mul,
      Finset.sum_add_distrib, Matrix.mul_apply]
    congr 1
    · simp [Pi.single_apply, apply_ite (MvPolynomial.eval _)]
    · rw [Finset.mul_sum]; simp only [mul_assoc]
end LateralTheory.DivDb.TangentFieldExtension
