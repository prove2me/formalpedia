-- Prove2me | solution 1 for UnitaryProducts.Dressed.integral_affine
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:11:58.729827+00:00
-- url     : https://prove2.me/submissions/f66bc0a6-751f-4dbc-9140-73f5c0c9ced4

module
public import Definitions.hex_e8.hex_86.Def_UnitaryProducts_Evolution_DuhamelIntegral
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_5e.hex_20.Def_UnitaryProducts_Evolution_PiecewiseDressedComparison

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts UnitaryProducts.Dressed
open Real Set MeasureTheory
namespace UnitaryProducts.Dressed
theorem _root_.solution (a b c k : ℝ) :
    (∫ t in a..b, (t-c)*k) = ((b-c)^2/2-(a-c)^2/2)*k := by
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id intervalIntegrable_const,
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring
end UnitaryProducts.Dressed
