-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.R3.UUS_le_BB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:17:59.735773+00:00
-- url     : https://prove2.me/submissions/54d774dd-bc48-40c7-8638-4e679632e220

import Definitions.hex_72.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MemInvCoeIdeal
import Definitions.hex_21.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SecondFlagXsLeBigBlock
import Theorems.hex_f0.hex_1d.Thm_Formalism_L2_SG_Pf_Cnt_R3_z_mem_MMg
import Theorems.hex_3c.hex_46.Thm_P2M_Formalism_L2_SG_Pf_Cnt_R3_z__mem_MMg_3057dd389ce8
import Theorems.hex_58.hex_6a.Thm_Formalism_L2_SG_Pf_Cnt_R3_MMg_le_BB
import Theorems.hex_b8.hex_76.Thm_Formalism_L2_SG_Pf_Cnt_R3_flag_xs_le_big_block
import Theorems.hex_52.hex_6c.Thm_Formalism_L2_SG_Pf_Cnt_R3_second_flag_xs_le_big_block

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.CntLocal
open Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.R3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : Formalism.BasicNotions.D7) {T T' : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (F' : LFlag (VS D) D.R.rS T')
namespace Formalism.L2.SG.Pf.Cnt.R3
theorem _root_.solution : UUS D F0 F' ≤ BB D F0 F' := by
  refine sup_le (sup_le (sup_le (flag_xs_le_big_block D F0 F') ?_) (second_flag_xs_le_big_block D F0 F')) ?_
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact MMg_le_BB D F0 F' (z_mem_MMg D F0 F')
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact MMg_le_BB D F0 F' (z'_mem_MMg D F0 F')
end Formalism.L2.SG.Pf.Cnt.R3
