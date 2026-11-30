-- Prove2me | solution 1 for QEC.Locality.volume_packingBox
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T17:37:43.2039+00:00
-- url     : https://prove2.me/submissions/03943910-0e3e-4489-bbfd-156fdf57add4

import Definitions.hex_6c.hex_6f.Def_QEC_Locality_OptimalTradeoff_Interaction
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Prod
import Definitions.hex_d6.hex_ef.Def_QEC_Locality_OptimalTradeoff_PackingTiling
import Theorems.hex_2e.hex_60.Thm_QEC_Locality_two_mul_packingRadius

set_option autoImplicit false
open MeasureTheory Set Metric
noncomputable section
open scoped ENNReal
open QEC QEC.Locality
attribute [local instance] QEC.Locality.instClassicalDecidable
namespace QEC.Locality
theorem _root_.solution (p : ℝ × ℝ) :
    volume (packingBox p) = ENNReal.ofReal (1 / 2 : ℝ) := by
  rw [packingBox, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
    Real.volume_Ioo, Real.volume_Ioo]
  rw [show p.1 + packingRadius - (p.1 - packingRadius) = 2 * packingRadius by ring,
    show p.2 + packingRadius - (p.2 - packingRadius) = 2 * packingRadius by ring,
    two_mul_packingRadius]
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ Real.sqrt 2 / 2)]
  congr 1
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
end QEC.Locality
