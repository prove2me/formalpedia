-- Prove2me | solution 2 for GlobalTheory.RiemannThetaModel.siegelUpperHalfSpace_eq_siegelH
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:58:45.512959+00:00
-- url     : https://prove2.me/submissions/31bb71eb-44c6-4501-aa71-3df8db837121

import Mathlib
import Definitions.hex_69.hex_88.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsEventuallyNormRiemannThetaTermLe
import Definitions.hex_a0.hex_03.Def_ReciprocityTheory_ThetaQuasiPeriods_Change
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_12.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_NormSqRiemannThetaMulExpPeriodic
import Theorems.hex_7a.hex_ca.Thm_GlobalTheory_siegelUpperHalfSpace_eq_siegelH

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Matrix
open scoped Real
noncomputable section
open GlobalTheory GlobalTheory.RiemannThetaModel
variable {ι : Type*} [Fintype ι]
theorem solution :
    siegelUpperHalfSpace ι = ReciprocityTheory.PTheta.SiegelH ι := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
