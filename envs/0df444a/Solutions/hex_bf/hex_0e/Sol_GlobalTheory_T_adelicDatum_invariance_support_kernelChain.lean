-- Prove2me | solution 1 for GlobalTheory.T.adelicDatum_invariance_support_kernelChain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:44:09.176058+00:00
-- url     : https://prove2.me/submissions/e807ccc2-4c55-4dbc-8e81-b29c220d7d61

import Mathlib
import Definitions.hex_85.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicDatumInvarianceSupportKernelChain
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_38.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicDatumInvarianceSupportKernelChainStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_45.hex_f8.Thm_GlobalTheory_TwV_sizeLaw_of_tie


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : UnderTie (fun {D L hT Gi Gl Kc Y cX ex t u μ St} A dtU a => PtEx A a → SizeLaw A a) := by
  first | exact @GlobalTheory.TwV.sizeLaw_of_tie | exact GlobalTheory.TwV.sizeLaw_of_tie | (intros; apply GlobalTheory.TwV.sizeLaw_of_tie <;> assumption)
end _root_.GlobalTheory.T
