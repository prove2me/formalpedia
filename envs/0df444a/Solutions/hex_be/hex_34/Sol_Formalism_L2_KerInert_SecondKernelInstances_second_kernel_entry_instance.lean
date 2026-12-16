-- Prove2me | solution 1 for Formalism.L2.KerInert.SecondKernelInstances.second_kernel_entry_instance
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:03:34.194361+00:00
-- url     : https://prove2.me/submissions/3fa734bc-f550-4401-b45c-b6bfc4af7322

import Definitions.hex_e7.hex_34.Def_Formalism_LocalToGlobal_InertKernelTheory_SecondKernelEntrywiseLastLevel
import Definitions.hex_6d.hex_47.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SecondKernelNonzeroUnit
import Definitions.hex_ea.hex_f9.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SecondKernelInstances
import Theorems.hex_9e.hex_82.Thm_Formalism_L2_KerInert_SecondKernelInstances_second_kernel_chain_instance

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
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.SecondKernelInstances
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.KerInert.K2
namespace Formalism.L2.KerInert.SecondKernelInstances
theorem _root_.solution : SecondKernelEntrywise := by
  intro D L hT Gi Gl Kc0 Dx cX ex t u μ w h _ Fl Lv Ch KA std vp unif eO eO_spec dG dG_spec om Y ι Rd Sr hTs j hj
  exact second_kernel_chain_instance D L hT Gi Gl Kc0 Dx cX ex t u μ w h Fl Lv Ch KA std vp unif eO eO_spec dG dG_spec om Y ι Rd Sr j
    (by omega) (hTs j hj)
end Formalism.L2.KerInert.SecondKernelInstances
