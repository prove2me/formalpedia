-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.xnC_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:22:19.141077+00:00
-- url     : https://prove2.me/submissions/e2ac8fad-c016-42f2-913b-1b5a1f5457df

import Definitions.hex_83.hex_b8.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ColAddGenCastSuccRename
import Definitions.hex_0a.hex_cf.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_XiNorm
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_23.hex_5e.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_InitMinorIdEqLpMinor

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
theorem _root_.solution (M : ℕ) (mm : ℕ → ℕ) : 0 < Formalism.BranchingDeterminantCap.xnC M mm M := by
  unfold Formalism.BranchingDeterminantCap.xnC
  apply Finset.prod_pos
  intro q hq
  rw [Finset.mem_range] at hq
  have h1 : (q : ℝ) < M := by exact_mod_cast hq
  have h2 : (0 : ℝ) ≤ (mm q : ℝ) := Nat.cast_nonneg _
  linarith
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
