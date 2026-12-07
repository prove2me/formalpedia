-- Prove2me | solution 2 for ReciprocityTheory.Coh.LowDeg.cohomZeroEquivContinuous_cls_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:55:37.755721+00:00
-- url     : https://prove2.me/submissions/14464f8c-7509-4af7-a6d5-5ded1f1e4dce

import Definitions.hex_e0.hex_32.Def_ReciprocityTheory_GroupCohomology_ContinuousContractNth
import Definitions.hex_72.hex_5f.Def_ReciprocityTheory_GroupCohomology_ComapZeroCoboundariesEqBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.Coh
open ReciprocityTheory.Gal Cx
noncomputable section
universe u
variable {R : Type u} [CommRing R] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
open ReciprocityTheory.Coh.LowDeg
variable (M : TRep R G)
theorem solution (x : M.coch.X 0) (hx : M.coch.d 0 x = 0) :
    (cohomZeroEquivContinuous M (M.coch.cls 0 x hx) : M.V) = x.1 ![] := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
