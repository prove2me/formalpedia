-- Prove2me | solution 1 for Kyprianou.Ch05.twoMarkJumpDeficitIntegralV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T18:53:48.073963+00:00
-- url     : https://prove2.me/submissions/847056e6-d593-45b7-b253-db2516ba97bc

import Theorems.hex_af.hex_31.Thm_Kyprianou_Ch05_positiveLevyDeficitIntegrable
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory Set Filter Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- The two-mark Levy deficit integral is the difference of Laplace exponents less drift. -/
theorem solution (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (h : IsKilledLaplaceTriplet 0 d Pi Phi) (q gamma : Real)
    (hg : 0 ≤ gamma) (hq : gamma < q) :
    (∫ z in Ioi (0 : Real), (Real.exp (-gamma*z)-Real.exp (-q*z))/(q-gamma) ∂Pi) =
      (Phi q-Phi gamma)/(q-gamma)-d := by
  have hq' : 0 < q := hg.trans_lt hq
  have hIq := positiveLevyDeficitIntegrable Pi h.2.2.2.1 q hq'
  have hIg : IntegrableOn (fun z : Real => 1-Real.exp (-gamma*z)) (Ioi 0) Pi := by
    rcases hg.eq_or_lt with rfl | hp
    · simp
    · exact positiveLevyDeficitIntegrable Pi h.2.2.2.1 gamma hp
  have he (z : Real) : Real.exp (-gamma*z)-Real.exp (-q*z) =
      (1-Real.exp (-q*z))-(1-Real.exp (-gamma*z)) := by ring
  simp_rw [he]
  rw [integral_div,integral_sub hIq hIg,h.2.2.2.2 q hq'.le,h.2.2.2.2 gamma hg]
  field_simp [ne_of_gt (sub_pos.mpr hq)] <;> ring
