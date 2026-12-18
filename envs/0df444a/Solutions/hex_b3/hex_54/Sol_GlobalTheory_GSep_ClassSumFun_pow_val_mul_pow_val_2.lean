-- Prove2me | solution 2 for GlobalTheory.GSep.ClassSumFun.pow_val_mul_pow_val
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T05:21:32.701531+00:00
-- url     : https://prove2.me/submissions/9bf0e5d5-60f2-4794-9279-4afcfb2626e1

import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open scoped CategoryTheory.Obj
noncomputable section

theorem solution {M : Type} [Monoid M] {m : ℕ} [NeZero m] {q : M} (hq : q ^ m = 1) (x y : ZMod m) :
    q ^ x.val * q ^ y.val = q ^ (x + y).val := by
  rw [show (x + y).val = (x.val + y.val) % m from ZMod.val_add x y,
    ← pow_add, ← Nat.mod_add_div (x.val + y.val) m]
  simp [pow_add, pow_mul, hq]
