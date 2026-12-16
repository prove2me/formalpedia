-- Prove2me | solution 1 for Formalism.L2.KerInert.KernelStabilizer.stabilizer_restrict_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T04:22:55.638664+00:00
-- url     : https://prove2.me/submissions/3d8dc2cd-b7fc-486d-8c26-c785c20c26f2

import Definitions.hex_e7.hex_34.Def_Formalism_LocalToGlobal_InertKernelTheory_SecondKernelEntrywiseLastLevel
import Definitions.hex_3a.hex_42.Def_Formalism_LocalToGlobal_GroupLattices_ClassLocalOfEq
import Definitions.hex_db.hex_e3.Def_Formalism_LocalToGlobal_GroupLattices_StabilizerCount_StabiliserTrivialOfTiedChain
import Definitions.hex_50.hex_e7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WeightUpdateAtPlace
import Definitions.hex_1b.hex_d6.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_KernelStabilizer
import Theorems.hex_43.hex_f6.Thm_Formalism_L2_Col_GSD_card_stab_smul
import Theorems.hex_fd.hex_c0.Thm_Formalism_L2_G_Cmp_Fib_cls_iff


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
theorem _root_.solution : TieStabRestIff := by
  intro D ex cc u μ w h _ Fl Lv Ch KA std vp unif eO eO_spec dG dG_spec om Y
  constructor
  · intro hR j h1 hj La hLa
    exact hR j h1 hj La.1 La.2 (Y.Rep_lat j La hLa)
  · intro hT j h1 hj a L hL
    have hjm : j ≤ Fl.mm := KA.fl_m ▸ hj
    obtain ⟨L0, ⟨hmem, γ, hγ⟩, -⟩ := Y.Rep_ex j hjm a L hL
    have hL0 : (Fl.Pj j).IsLatTup L0 := Y.Rep_lat j (a, L0) hmem
    have hc : KA.cls j a L0 = KA.cls j a L :=
      (KA.cls_iff j hj a a L0 L hL0 hL).2 ⟨rfl, γ, hγ⟩
    have h0 := hT j h1 hj (a, L0) hmem
    rw [← hc, h0, hγ, Formalism.L2.G.Pend.card_stab_smul (Lv.lev j a) γ L0]
    rfl
end Formalism.L2.KerInert.KernelStabilizer
