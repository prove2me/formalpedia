-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.rowAct_dpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:16:22.316625+00:00
-- url     : https://prove2.me/submissions/6c161726-c9b6-41a0-8590-b3f3c9deca1b

import Definitions.hex_d0.hex_cc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_FockSelfImEqZero
import Definitions.hex_e0.hex_49.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingNormalisedOfAdjoint
import Theorems.hex_91.hex_13.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_rowAct_lpMinor_full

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
theorem _root_.solution (n c : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    rowAct ℂ A (dpow n c) = C (A.det ^ c) * dpow n c := by
  unfold dpow
  rw [map_pow, rowAct_lpMinor_full, mul_pow, C_pow]
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
