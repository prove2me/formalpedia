-- Prove2me | solution 1 for GlobalTheory.Mem.Top.GroupRetwisting.RetwistG.strengthen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:15:39.866803+00:00
-- url     : https://prove2.me/submissions/246a2852-568d-41e0-80ce-693f722530fd

import Mathlib
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RationalRootsDef
import Definitions.hex_e1.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RecExGOfRecAtG
import Definitions.hex_9c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpreadLamOfLe
import Definitions.hex_ff.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToMapSurj
import Definitions.hex_a6.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotBaseCondFalse
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_c8.hex_f4.Thm_GlobalTheory_EX_DC_HostExQW_imp
import Theorems.hex_96.hex_b4.Thm_GlobalTheory_EX_DC_HostWW_imp
import Theorems.hex_88.hex_aa.Thm_GlobalTheory_EX_DC_ObjC_imp
import Theorems.hex_69.hex_e8.Thm_GlobalTheory_EX_HostExP_imp
import Theorems.hex_89.hex_29.Thm_GlobalTheory_EX_HostExW_imp
import Theorems.hex_f4.hex_52.Thm_GlobalTheory_EX_KitExW_imp
import Theorems.hex_fa.hex_81.Thm_GlobalTheory_EX_KitEx_imp
import Theorems.hex_4e.hex_02.Thm_GlobalTheory_EX_OB_RecEx_imp
import Theorems.hex_f4.hex_51.Thm_GlobalTheory_EX_SzRow_imp
import Theorems.hex_1b.hex_7b.Thm_GlobalTheory_Mem_Top_EvG_imp
import Theorems.hex_6e.hex_4e.Thm_GlobalTheory_Mem_Top_LgOn_imp
import Theorems.hex_72.hex_ce.Thm_GlobalTheory_Mem_Top_RecAtG_imp
import Theorems.hex_9b.hex_4a.Thm_P2M_GlobalTheory_Mem_Top_large__imp_d2106af18c96


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits Formalism.L2.Host Formalism.L2.GlobalTheoryTheory GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem NumberField IsDedekindDomain
namespace GlobalTheory.Mem.Top.GroupRetwisting
namespace RetwistG
theorem _root_.solution {Q Q₁ Q' : V4.Slot} (hR : RetwistG Q Q') (h : ∀ K X f T c, Q₁ K X f T c → Q K X f T c) :
    RetwistG Q₁ fun K X f T c => Q' K X f T c ∧ Q₁ K X f T c :=
  EvG.imp hR fun _ _ _ _ _ H X f T c q e A S₂ hS =>
    let ⟨B', f', T', a1, a2, a3, a4, a5, a6⟩ := H X f T c (h _ _ _ _ _ q) e A S₂ hS
    ⟨B', f', T', a1, a2, a3, a4, a5, fun C W V S N G c' q' =>
      (a6 C W V S N G c' (h _ _ _ _ _ q')).imp_right fun t => ⟨t, q'⟩⟩
end RetwistG
end GlobalTheory.Mem.Top.GroupRetwisting
