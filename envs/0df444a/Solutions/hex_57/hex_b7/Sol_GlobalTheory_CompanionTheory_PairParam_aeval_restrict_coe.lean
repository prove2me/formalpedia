-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PairParam.aeval_restrict_coe
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:20:01.927754+00:00
-- url     : https://prove2.me/submissions/fff4d8a8-e885-4028-93fa-0eb2ffcd3de1

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Module.Submodule.LinearMap

set_option autoImplicit false

open Polynomial

theorem solution {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (f : Module.End K V) (W : Submodule K V) (hW : ∀ x ∈ W, f x ∈ W)
    (p : K[X]) (w : W) :
    ((aeval (f.restrict hW : Module.End K W) p) w : V) = aeval f p (w : V) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, Submodule.coe_add, hp, hq]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, Module.End.mul_apply,
      Module.algebraMap_end_apply, Submodule.coe_smul]
    rw [Module.End.pow_restrict n hW]
    rfl

