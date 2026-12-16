-- Prove2me | solution 1 for Formalism.L2.KerInert.SecondKernelStabilizers.stabilizer_any_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:51:20.97621+00:00
-- url     : https://prove2.me/submissions/f248d539-0df2-462c-bcce-34605e379b58

import Definitions.hex_1b.hex_d6.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_KernelStabilizer
import Definitions.hex_72.hex_fe.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsStabEq
import Definitions.hex_0b.hex_b4.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SecondKernelStabilizers
import Theorems.hex_8e.hex_23.Thm_Formalism_L2_KerInert_KernelStabilizer_stabilizer_all_instances


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelInstances Formalism.L2.KerInert.KernelStabilizer
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.SecondKernelStabilizers
namespace Formalism.L2.KerInert.SecondKernelStabilizers
theorem _root_.solution : TieStabAny := by
  intro D c Tw u μ w h _ Fl Lv K I H hS Gt Ch hCh std vp unif eO eO_spec dG dG_spec om Y hU hS0 j hj
  exact stabilizer_all_instances D Tw c u μ w h Fl Lv Ch (CmpJ.kerAtMu_any K H hS Gt Ch hCh) std vp unif eO eO_spec dG dG_spec om Y
    hU hS0 K.stab_eq j hj
end Formalism.L2.KerInert.SecondKernelStabilizers
