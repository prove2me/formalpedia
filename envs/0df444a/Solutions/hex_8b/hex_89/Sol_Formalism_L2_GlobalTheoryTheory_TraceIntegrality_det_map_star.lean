-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.det_map_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:41:22.032042+00:00
-- url     : https://prove2.me/submissions/0193c829-1275-413a-a8fe-26e2c089a724

import Definitions.hex_d0.hex_cc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_FockSelfImEqZero
import Definitions.hex_e0.hex_49.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingNormalisedOfAdjoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility Formalism.MainNotions.flipTwoThree
open Formalism.REAL (fockF)
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution {n : ℕ} (g : Matrix (Fin n) (Fin n) ℂ) : (g.map star).det = star g.det := by
  have h := RingHom.map_det (starRingEnd ℂ) g
  rw [starRingEnd_apply] at h
  rw [h]
  rfl
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
