-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.fockF_self_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:08:50.724607+00:00
-- url     : https://prove2.me/submissions/4ca23c12-398f-455e-a497-e78dd840c23a

import Definitions.hex_83.hex_b8.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ColAddGenCastSuccRename
import Definitions.hex_0a.hex_cf.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_XiNorm
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_23.hex_5e.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_InitMinorIdEqLpMinor
import Theorems.hex_4e.hex_2d.Thm_Formalism_GradedWeylDivisibility_LFockb_fockF_self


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
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution {σ : Type} (f : MvPolynomial σ ℂ) : Formalism.REAL.fockF f f = ((Formalism.BranchingDeterminantCap.xnN f : ℝ) : ℂ) := by
  unfold Formalism.BranchingDeterminantCap.xnN
  rw [Formalism.GradedWeylDivisibility.LFockb_fockF_self, Complex.ofReal_re]
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
