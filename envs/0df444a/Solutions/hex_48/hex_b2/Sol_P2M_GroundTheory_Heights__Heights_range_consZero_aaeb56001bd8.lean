-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_range_consZero_aaeb56001bd8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:01:23.6764+00:00
-- url     : https://prove2.me/submissions/c98459f8-cc08-4242-8e3b-5541b5308d3f

import Mathlib
import Definitions.hex_13.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeIdeal
import Definitions.hex_3b.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeDetIdeal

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
open NumberField Matrix
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
omit [NumberField K]
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution (r : ℕ) :
    LinearMap.range (consZero (K := K) r) = LinearMap.ker (LinearMap.proj 0) := by
  ext x
  simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.proj_apply]
  constructor
  · rintro ⟨y, rfl⟩; rfl
  · intro hx
    refine ⟨Fin.tail x, ?_⟩
    rw [← Fin.cons_self_tail x, hx]
    rfl
end GroundTheory.Heights₂.Heights
