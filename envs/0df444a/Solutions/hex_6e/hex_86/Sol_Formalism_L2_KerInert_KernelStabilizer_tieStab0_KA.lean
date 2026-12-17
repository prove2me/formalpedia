-- Prove2me | solution 1 for Formalism.L2.KerInert.KernelStabilizer.tieStab0_KA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:01:11.517386+00:00
-- url     : https://prove2.me/submissions/0f2841d8-0ea2-42cd-833a-6f3e19b9efa2

import Definitions.hex_e7.hex_34.Def_Formalism_LocalToGlobal_InertKernelTheory_SecondKernelEntrywiseLastLevel
import Definitions.hex_3a.hex_42.Def_Formalism_LocalToGlobal_GroupLattices_ClassLocalOfEq
import Definitions.hex_db.hex_e3.Def_Formalism_LocalToGlobal_GroupLattices_StabilizerCount_StabiliserTrivialOfTiedChain
import Definitions.hex_50.hex_e7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WeightUpdateAtPlace
import Definitions.hex_1b.hex_d6.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_KernelStabilizer
import Theorems.hex_f7.hex_94.Thm_Formalism_L2_KerInert_KernelStabilizer_stabilizer_base_agrees
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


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
theorem _root_.solution {D : D7} {Gt : GatTies D} {cc : LatCmp D} (Gd : Formalism.L2.G.GroupCompatibilityAll D Gt cc)
    {inQ : D.what₂.Tup → IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers D.host.F) → Prop}
    (T : Formalism.L2.Herm.TwChTied D inQ) {ex : TwForms D} {u : D.what₂.Word} {μ : D.what₂.Tup} {w : D.what₂.places.Pl}
    {h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)} [Fact (D.what₂.places.resChar w).Prime]
    {Fl : Fills (D.gat u w h)} {Lv : Levels Fl} {Ch : Chain Lv} (KA : TwTie.KerAtMu D cc ex u μ w h Ch)
    {std vp unif eO eO_spec dG dG_spec om}
    (Y : Pend (sysAt Ch std vp unif eO eO_spec dG dG_spec om)) :
    TieStabAt (Y := Y) u μ KA.cls 0 :=
  stabilizer_base_agrees D Gt cc Gd inQ T u μ w h Fl Lv Ch std vp unif eO eO_spec dG dG_spec om Y KA.cls
end Formalism.L2.KerInert.KernelStabilizer
