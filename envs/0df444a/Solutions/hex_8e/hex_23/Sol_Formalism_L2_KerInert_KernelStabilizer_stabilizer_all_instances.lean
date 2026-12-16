-- Prove2me | solution 1 for Formalism.L2.KerInert.KernelStabilizer.stabilizer_all_instances
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:12:48.955766+00:00
-- url     : https://prove2.me/submissions/ed83fe18-200d-4066-8915-15e08168c9b3

import Definitions.hex_e7.hex_34.Def_Formalism_LocalToGlobal_InertKernelTheory_SecondKernelEntrywiseLastLevel
import Definitions.hex_3a.hex_42.Def_Formalism_LocalToGlobal_GroupLattices_ClassLocalOfEq
import Definitions.hex_db.hex_e3.Def_Formalism_LocalToGlobal_GroupLattices_StabilizerCount_StabiliserTrivialOfTiedChain
import Definitions.hex_50.hex_e7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WeightUpdateAtPlace
import Definitions.hex_1b.hex_d6.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_KernelStabilizer
import Theorems.hex_85.hex_3e.Thm_Formalism_L2_KerInert_KernelStabilizer_stabilizer_base_instance
import Theorems.hex_88.hex_05.Thm_Formalism_L2_KerInert_KernelStabilizer_stabilizer_restrict_iff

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
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.KernelStabilizer
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.KerInert.SecondKernelInstances
namespace Formalism.L2.KerInert.KernelStabilizer
theorem _root_.solution : TieStabAllInst := by
  intro D ex cc u μ w h _ Fl Lv Ch KA std vp unif eO eO_spec dG dG_spec om Y hU hS hR j hj
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · subst h0
    exact stabilizer_base_instance D ex cc u μ w h Fl Lv Ch KA std vp unif eO eO_spec dG dG_spec om Y KA.cls hU hS
  · exact (stabilizer_restrict_iff D ex cc u μ w h Fl Lv Ch KA std vp unif eO eO_spec dG dG_spec om Y).1 hR j hpos hj
end Formalism.L2.KerInert.KernelStabilizer
