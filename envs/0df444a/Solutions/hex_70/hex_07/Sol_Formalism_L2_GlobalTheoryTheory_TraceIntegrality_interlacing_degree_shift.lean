-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.interlacing_degree_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T10:55:04.490078+00:00
-- url     : https://prove2.me/submissions/a1bf9f1c-6e67-4dff-b22f-73014df40b94

import Definitions.hex_c0.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_Statement
import Definitions.hex_b0.hex_f6.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLinks
import Definitions.hex_14.hex_2a.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Numeric
import Definitions.hex_c1.hex_05.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Interlace
import Definitions.hex_ed.hex_dc.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LFockbLemmas
import Definitions.hex_60.hex_6a.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingLinkFamilyNormalised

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
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution {n : ℕ} (lam : Fin (n + 1) → ℤ) (sg : Fin n → ℤ) (c : ℤ) :
    Formalism.BranchingDeterminantCap.d0 (fun i => lam i + c) (fun i => sg i + c) = Formalism.BranchingDeterminantCap.d0 lam sg := by
  unfold Formalism.BranchingDeterminantCap.d0
  exact Finset.sum_congr rfl fun i _ => by ring
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
