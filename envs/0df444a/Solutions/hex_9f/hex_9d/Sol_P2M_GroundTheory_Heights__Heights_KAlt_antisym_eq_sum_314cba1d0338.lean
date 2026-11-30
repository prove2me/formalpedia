-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_KAlt_antisym_eq_sum_314cba1d0338
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-24T03:57:40.301309+00:00
-- url     : https://prove2.me/submissions/6b5ba23a-b688-42b2-ae7a-bd0bed5b7917

import Mathlib
import Definitions.hex_90.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_KernelsRest
import Definitions.hex_33.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_AltPush

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial Finset
noncomputable section
open GroundTheory.Heights₂.Heights.KAlt
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace GroundTheory.Heights₂.Heights.KAlt
theorem _root_.solution (H : MvPolynomial ι ℚ) : antisym H = ∑ w, sgnP w * rename w H := by
  unfold antisym
  refine sum_congr rfl fun w _ => ?_
  rw [Algebra.smul_def, map_intCast]
  rfl
end GroundTheory.Heights₂.Heights.KAlt
