-- Prove2me | solution 1 for Formalism.L2.KerInert.SecondKernelSharpWeights.sharp_forms_of_true_hyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:01:12.513462+00:00
-- url     : https://prove2.me/submissions/dee6db21-d4f2-4fed-bcbf-4bf362c25312

import Definitions.hex_e8.hex_a1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsSharp
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_cd.hex_6a.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SecondKernelSharpWeights
import Theorems.hex_cd.hex_74.Thm_Formalism_L2_KerInert_SecondKernelSharpWeights_sharp_forms_at_inert
import Theorems.hex_96.hex_58.Thm_Formalism_L2_KerInert_SecondKernelSharpWeights_sharp_weight_formula
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.SecondKernelSharpWeights
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.KerInert.K2 Formalism.L2.KerInert.SecondKernelInstances
namespace Formalism.L2.KerInert.SecondKernelSharpWeights
theorem _root_.solution : FormsSharpAtOfTrue := by
  intro hSP D L hT Gi Gl Kc0 Dx cX ex t u μ j hj hTW
  refine sharp_forms_at_inert hSP D L hT Gi Gl Kc0 Dx cX ex t u μ j hj.le ?_
  intro x c
  exact hTW (fun τ r => (nuT D u j τ r : ℤ) - (D.chTw u μ).sSharp j τ) (fun τ r => sharp_weight_formula D ex.tw u μ j hj τ r) x c
end Formalism.L2.KerInert.SecondKernelSharpWeights
