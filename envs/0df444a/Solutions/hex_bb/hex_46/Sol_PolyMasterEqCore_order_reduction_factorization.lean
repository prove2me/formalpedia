-- Prove2me | solution 1 for PolyMasterEqCore.order_reduction_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:03:02.834136+00:00
-- url     : https://prove2.me/submissions/268ddb2e-2050-4c90-9888-a5b4c6276724

import Definitions.hex_64.hex_ee.Def_PolyMasterEqCore_9SRBQA
import Theorems.hex_1e.hex_27.Thm_PolyMasterEqCore_polyOp_conv_eq_comp

open PolyMasterEqCore

theorem solution (p q : List Int) (E : Nat → Int)
    (hQ : ∀ t, applyPoly q E t = 0) :
    ∀ t, applyPoly (polyMul p q) E t = 0 := by
  have hzero : ∀ (r : List Int) (F : Nat → Int), (∀ s, F s = 0) → ∀ t, applyPoly r F t = 0 := by
    intro r F hF
    induction r with
    | nil => intro _; rfl
    | cons c rs ih => intro t; unfold applyPoly; rw [hF t, Int.mul_zero, ih (t + 1)]; omega
  intro t
  rw [polyOp_conv_eq_comp]
  exact hzero p (applyPoly q E) hQ t
