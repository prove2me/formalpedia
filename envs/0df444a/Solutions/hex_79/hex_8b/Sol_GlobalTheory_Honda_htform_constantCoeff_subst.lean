-- Prove2me | solution 1 for GlobalTheory.Honda.htform_constantCoeff_subst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:10:20.189881+00:00
-- url     : https://prove2.me/submissions/e2dde9ab-1b7d-440f-8b3a-b001c122ce69

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_0b.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MultiplicationSeriesUnitCoeffNormLe
import Theorems.hex_9c.hex_f4.Thm_GlobalTheory_Honda_htform_coeff_subst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Honda
open PowerSeries
variable {K : Type} [NormedField K] [IsUltrametricDist K]
namespace GlobalTheory.Honda
theorem _root_.solution (A v : K⟦X⟧) (h0 : constantCoeff v = 0) :
    constantCoeff (A.subst v) = constantCoeff A := by
  rw [← coeff_zero_eq_constantCoeff_apply, htform_coeff_subst A v h0]
  simp
end GlobalTheory.Honda
