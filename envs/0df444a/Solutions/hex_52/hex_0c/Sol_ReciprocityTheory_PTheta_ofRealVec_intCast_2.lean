-- Prove2me | solution 2 for ReciprocityTheory.PTheta.ofRealVec_intCast
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:22:43.32114+00:00
-- url     : https://prove2.me/submissions/ce2cd16a-0c86-4256-b4b8-cb9effab261e

import Definitions.hex_d5.hex_66.Def_ReciprocityTheory_ThetaQuasiPeriods_ThetaQuasiPeriodStatement
import Definitions.hex_78.hex_8f.Def_ReciprocityTheory_ThetaQuasiPeriods_Transl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Complex Matrix
open ReciprocityTheory ReciprocityTheory.PTheta
variable {ι : Type*} [Fintype ι]
theorem solution (n : ι → ℤ) : ofRealVec (fun i => (n i : ℝ)) = ofIntVec n := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
