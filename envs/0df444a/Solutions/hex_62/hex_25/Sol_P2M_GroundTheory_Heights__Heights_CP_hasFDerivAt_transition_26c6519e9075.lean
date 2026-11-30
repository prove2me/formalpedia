-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_CP_hasFDerivAt_transition_26c6519e9075
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T20:51:03.434462+00:00
-- url     : https://prove2.me/submissions/70b71453-64b4-432e-958f-f09e5d4ce4df

import Mathlib
import Definitions.hex_c4.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyChern
import Definitions.hex_4d.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyTransition
import Theorems.hex_70.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_CP_transition_apply_24e824f0c46f
import Theorems.hex_a2.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_CP_hasFDerivAt_chartVec_a95f1fc8a3ee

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
open scoped ComplexConjugate Matrix
open Set
noncomputable section
variable {N : ℕ}
open GroundTheory.Heights₂.Heights.CP
namespace GroundTheory.Heights₂.Heights.CP
theorem _root_.solution (i j : Fin (N + 1)) {z : Fin N → ℂ} (hz : chartVec i z j ≠ 0) :
    HasFDerivAt (transition i j) (ContinuousLinearMap.pi fun k =>
      chartVec i z (j.succAbove k) • ((-(chartVec i z j ^ 2)⁻¹) •
          (ContinuousLinearMap.proj j).comp (liftCLM i)) +
        (chartVec i z j)⁻¹ • (ContinuousLinearMap.proj (j.succAbove k)).comp (liftCLM i)) z := by
  have hc := hasFDerivAt_pi'.mp (hasFDerivAt_chartVec (N := N) i z)
  have hfun : transition (N := N) i j =
      fun w k => chartVec i w (j.succAbove k) * (chartVec i w j)⁻¹ := by
    funext w k; rw [transition_apply, div_eq_mul_inv]
  rw [hfun]
  refine hasFDerivAt_pi.mpr fun k => ?_
  exact (hc (j.succAbove k)).mul ((hasDerivAt_inv hz).comp_hasFDerivAt z (hc j))
end GroundTheory.Heights₂.Heights.CP
