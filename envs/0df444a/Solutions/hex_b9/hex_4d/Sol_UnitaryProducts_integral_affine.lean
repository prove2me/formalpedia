-- Prove2me | solution 1 for UnitaryProducts.integral_affine
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:06:51.031489+00:00
-- url     : https://prove2.me/submissions/41ec4069-a574-4648-8f73-f1aec956da01

module
public import Definitions.hex_e1.hex_cc.Def_UnitaryProducts_Corrector_CommutatorRegularity
public import Definitions.hex_52.hex_56.Def_UnitaryProducts_Corrector_IntegratedComparison

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open Set UnitaryProducts.Corrector Real Complex MeasureTheory
namespace UnitaryProducts
theorem _root_.solution (a t p q : ℝ) :
    (∫ s in a..t, (p * (s - a) + q)) = p * (t - a) ^ 2 / 2 + q * (t - a) := by
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only
    [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id
        (intervalIntegrable_const (c := a)), integral_id,
      intervalIntegral.integral_const, smul_eq_mul]
  ring
end UnitaryProducts
