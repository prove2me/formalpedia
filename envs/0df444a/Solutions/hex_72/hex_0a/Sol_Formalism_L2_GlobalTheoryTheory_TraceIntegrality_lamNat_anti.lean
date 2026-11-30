-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.lamNat_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:31:06.518135+00:00
-- url     : https://prove2.me/submissions/3fc06630-d372-480c-82df-a0bb5d25c5eb

import Definitions.hex_d7.hex_0e.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_MapIntRatComplex
import Definitions.hex_c8.hex_d0.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingIntegralNormalised
import Theorems.hex_cb.hex_5e.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_natW_anti
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt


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
theorem _root_.solution {n : ℕ} (lt : DomWeight (n + 1)) : Antitone (lamNat lt) :=
  fun _ _ h => natW_anti lt (Fin.castSucc_le_castSucc_iff.mpr h)
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
