-- Prove2me | solution 2 for GlobalTheory.siegelUpperHalfSpace_eq_siegelH
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:04:30.352204+00:00
-- url     : https://prove2.me/submissions/39b55a8e-539f-4d38-af6a-8e9e5d39170b

import Mathlib
import Definitions.hex_e6.hex_e9.Def_ReciprocityTheory_ThetaQuasiPeriods_PeriodLattice
import Definitions.hex_69.hex_88.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsEventuallyNormRiemannThetaTermLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Matrix Filter Topology MeasureTheory
open scoped Real
noncomputable section
open GlobalTheory
variable {ι κ : Type*}
theorem solution (ι : Type*) [Fintype ι] :
    siegelUpperHalfSpace ι = ReciprocityTheory.PTheta.SiegelH ι := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
