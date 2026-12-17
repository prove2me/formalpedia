-- Prove2me | solution 1 for GlobalTheory.TwV.sizeLaw_of_tie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:24:00.523004+00:00
-- url     : https://prove2.me/submissions/3422e172-10fd-4b1b-af91-6eb2e8faaaf1

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_6c.hex_64.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TwChainWtSharpDivDe
import Definitions.hex_87.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastColumnStepDatumEqTwistTopDatum
import Definitions.hex_96.hex_59.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDatumInvarianceSupportTransportFramesStatement
import Definitions.hex_e5.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsVectorSameCouplingCosetAllBadPrimesStatement
import Definitions.hex_02.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BaseCosetRepresentativeBoundedAtBadPrimesStatement
import Definitions.hex_85.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicDatumInvarianceSupportKernelChain
import Theorems.hex_06.hex_e3.Thm_P2M_GlobalTheory_TwV_EntrySupportBounds_sizeLaw_of_tie__ad28e28d04f2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
namespace GlobalTheory.TwV
theorem _root_.solution : GlobalTheory.TwV.UnderTie (fun {D L hT Gi Gl Kc Y cX ex t u μ St} A dtU a => GlobalTheory.TwV.PtEx A a → GlobalTheory.TwV.SizeLaw A a) :=
  GlobalTheory.TwV.EntrySupportBounds.sizeLaw_of_tie'
end GlobalTheory.TwV
