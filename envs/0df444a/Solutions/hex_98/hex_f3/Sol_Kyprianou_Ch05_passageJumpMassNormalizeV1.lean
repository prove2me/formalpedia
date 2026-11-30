-- Prove2me | solution 1 for Kyprianou.Ch05.passageJumpMassNormalizeV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:32:35.217896+00:00
-- url     : https://prove2.me/submissions/56f0053a-3d1f-4f60-891e-3bb0fce226d6

import Theorems.hex_46.hex_aa.Thm_Kyprianou_Ch05_passageTriangleConstantMomentV1
import Mathlib
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false
/-- Jump mass is mean less drift. -/
theorem solution
    (Pi : Measure Real) [SigmaFinite Pi] (d mu : Real)
    (hd : 0 ≤ d) (hmu : 0 < mu)
    (hm : ENNReal.ofReal mu = ENNReal.ofReal d +
      ∫⁻ v in Ioi (0 : Real), ENNReal.ofReal v ∂Pi) :
    (∫ y in Ici (0 : Real), ∫ z in Ioi y, (1 : Real) ∂Pi ∂volume) = mu-d := by
  have hfin : ENNReal.ofReal d + (∫⁻ v in Ioi (0 : Real), ENNReal.ofReal v ∂Pi) ≠ ⊤ := by
    rw [← hm]
    exact ENNReal.ofReal_ne_top
  have hv := (ENNReal.add_ne_top.mp hfin).2
  rw [passageTriangleConstantMomentV1 Pi (lt_top_iff_ne_top.mpr hv)]
  have he := congrArg ENNReal.toReal hm
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hv,
    ENNReal.toReal_ofReal hmu.le, ENNReal.toReal_ofReal hd] at he
  linarith
