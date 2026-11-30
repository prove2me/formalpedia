-- Prove2me | solution 1 for Kyprianou.Ch05.stableReferenceLevyTailV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T18:49:14.860776+00:00
-- url     : https://prove2.me/submissions/03c6855c-7d19-48fb-bf41-1b26aa95d326

import Mathlib
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05
/-- Positive tail of the reference stable Levy measure. -/
theorem solution (alpha r : Real) (ha : 0 < alpha) (hb : alpha < 1) (hr : 0 < r) :
    ((volume.restrict (Ioi (0 : Real))).withDensity
      (fun z : Real => ENNReal.ofReal (z^(-1-alpha)/(-Real.Gamma (-alpha))))) (Ioi r) = ENNReal.ofReal (r^(-alpha)/Real.Gamma (1-alpha)) := by
  have hg : 0 < Real.Gamma (1-alpha) := Real.Gamma_pos_of_pos (by linarith)
  have he : Real.Gamma (1-alpha) = alpha * (-Real.Gamma (-alpha)) := by
    rw [show 1-alpha = -alpha+1 by ring,Real.Gamma_add_one (by linarith : -alpha ≠ 0)]
    ring
  have hd : 0 < -Real.Gamma (-alpha) :=
    pos_of_mul_pos_right (he ▸ hg) ha.le
  rw [withDensity_apply _ measurableSet_Ioi,
    Measure.restrict_restrict_of_subset (Ioi_subset_Ioi hr.le)]
  have hi : IntegrableOn (fun z : Real => z^(-1-alpha)/(-Real.Gamma (-alpha))) (Ioi r) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -1-alpha < -1) hr).div_const _
  have hn : 0 ≤ᵐ[volume.restrict (Ioi r)] (fun z : Real =>
      z^(-1-alpha)/(-Real.Gamma (-alpha))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    exact div_nonneg (Real.rpow_nonneg (hr.le.trans hz.le) _) hd.le
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,integral_div,
    integral_Ioi_rpow_of_lt (by linarith : -1-alpha < -1) hr,
    show -1-alpha+1 = -alpha by ring,he]
  congr 1
  field_simp [ha.ne',hd.ne'] <;> ring
