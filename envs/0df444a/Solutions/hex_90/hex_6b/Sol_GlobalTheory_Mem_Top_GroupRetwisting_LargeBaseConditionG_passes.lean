-- Prove2me | solution 1 for GlobalTheory.Mem.Top.GroupRetwisting.LargeBaseConditionG.passes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:29:29.063489+00:00
-- url     : https://prove2.me/submissions/a6cf118e-89e8-4859-8199-aedc8ff707e1

import Mathlib
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RationalRootsDef
import Definitions.hex_e1.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RecExGOfRecAtG
import Definitions.hex_9c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpreadLamOfLe
import Definitions.hex_ff.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToMapSurj
import Definitions.hex_a6.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotBaseCondFalse
import Theorems.hex_df.hex_a8.Thm_GlobalTheory_Mem_Top_GroupRetwisting_ExportG_anti
import Theorems.hex_79.hex_53.Thm_GlobalTheory_Mem_Top_GroupRetwisting_RetwistG_strengthen
import Theorems.hex_48.hex_d0.Thm_Formalism_DivisionValues_W5_anti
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
import Theorems.hex_a1.hex_b6.Thm_GlobalTheory_Mem_Top_EvG_inter
import Theorems.hex_6e.hex_4e.Thm_GlobalTheory_Mem_Top_LgOn_imp
import Theorems.hex_20.hex_be.Thm_GlobalTheory_Mem_Top_LgOn_inter
import Theorems.hex_72.hex_ce.Thm_GlobalTheory_Mem_Top_RecAtG_imp
import Theorems.hex_9b.hex_4a.Thm_P2M_GlobalTheory_Mem_Top_large__imp_d2106af18c96
import Theorems.hex_1a.hex_5c.Thm_P2M_GlobalTheory_Mem_Top_large__inter_5dff088e728b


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
namespace LargeBaseConditionG
theorem _root_.solution {KP : BaseP} {Q Q' R : V4.Slot} (h : LargeBaseConditionG KP Q R) (h1 : ExTrueG KP Q) (h2 : ExportG Q) (h3 : RetwistG Q Q') :
    ExTrueG KP (fun K X f T c => Q K X f T c ∧ R K X f T c) ∧ ExportG (fun K X f T c => Q K X f T c ∧ R K X f T c) ∧
      RetwistG (fun K X f T c => Q K X f T c ∧ R K X f T c) fun K X f T c => Q' K X f T c ∧ R K X f T c := by
  refine ⟨(EvG.inter h h1).imp fun K _ _ _ _ H => (H.1.inter H.2).imp fun B f T _ t k => ?_, h2.anti fun _ _ _ _ _ q => q.1,
    EvG.imp (h3.strengthen (Q₁ := fun K X f T c => Q K X f T c ∧ R K X f T c) fun _ _ _ _ _ q => q.1) fun K _ _ _ _ H X f T c q e A S₂ a => ?_⟩
  · obtain ⟨C, W, V, S, N, G, c, q⟩ := t.2 k
    exact ⟨C, W, V, S, N, G, c, q, t.1 k C W V S N G c q⟩
  · obtain ⟨B', f', T', a1, a2, a3, a4, a5, a6⟩ := H X f T c q e A S₂ a
    exact ⟨B', f', T', a1, a2, a3, a4, a5, fun C W V S N G c' q' =>
      (a6 C W V S N G c' q').imp_right fun t => ⟨t.1, t.2.2⟩⟩
end LargeBaseConditionG
end GlobalTheory.Mem.Top.GroupRetwisting
