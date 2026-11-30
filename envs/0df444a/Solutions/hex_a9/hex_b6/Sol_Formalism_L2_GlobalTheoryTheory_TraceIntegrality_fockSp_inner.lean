-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.fockSp_inner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:37:15.611131+00:00
-- url     : https://prove2.me/submissions/01c158e4-1024-44cb-b3cc-1fe2ec2b67ac

import Definitions.hex_60.hex_6a.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingLinkFamilyNormalised
import Definitions.hex_23.hex_5e.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_InitMinorIdEqLpMinor
import Definitions.hex_9f.hex_91.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchMap
import Definitions.hex_a8.hex_5b.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchScale
import Definitions.hex_59.hex_4e.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LFocksLemmas
import Definitions.hex_d0.hex_cc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_FockSelfImEqZero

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
open Formalism.REAL (fockF)
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution {σ : Type} (f g : FockSp σ) :
    (inner ℂ f g : ℂ) = fockF (show MvPolynomial σ ℂ from g) (show MvPolynomial σ ℂ from f) := rfl
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
