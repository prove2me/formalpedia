-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.branching_link_of_adjoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T01:40:31.659679+00:00
-- url     : https://prove2.me/submissions/44650c21-4175-4e88-b745-8569b17ed793

import Definitions.hex_d0.hex_cc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_FockSelfImEqZero
import Definitions.hex_e0.hex_49.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingNormalisedOfAdjoint
import Theorems.hex_d8.hex_c0.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_branching_normalised_of_adjoint
import Theorems.hex_07.hex_8a.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_branching_link_of_normalised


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
theorem _root_.solution (h : AdjointIntegrality) : Link3 := branching_link_of_normalised (branching_normalised_of_adjoint h)
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
