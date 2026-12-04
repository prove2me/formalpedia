-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.R3.BB_le_U
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:10:06.597421+00:00
-- url     : https://prove2.me/submissions/ef18e3b0-9f84-431d-85a6-34e7cb4c289e

import Definitions.hex_72.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MemInvCoeIdeal
import Definitions.hex_21.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SecondFlagXsLeBigBlock
import Theorems.hex_20.hex_5b.Thm_Formalism_L2_SG_Pf_Cnt_R3_f_mem_U
import Theorems.hex_23.hex_ed.Thm_P2M_Formalism_L2_SG_Pf_Cnt_R3_f__mem_U_1ef31c1c2a46
import Theorems.hex_9c.hex_4a.Thm_Formalism_L2_SG_Pf_Cnt_R3_flag_x_le_pair_span
import Theorems.hex_60.hex_b3.Thm_Formalism_L2_SG_Pf_Cnt_R3_second_flag_x_le_pair_span
import Theorems.hex_7d.hex_4d.Thm_Formalism_L2_SG_Pf_Cnt_R3_XS_le_X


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
theorem _root_.solution : BB D F0 F' ≤ (UPair D F0 F').restrictScalars (𝓞 D.host.E) := by
  refine sup_le (sup_le ?_ ((XS_le_X D F0).trans ?_)) ((XS_le_X D F'.fl).trans ?_)
  · rw [MMg, Submodule.span_le]
    rintro _ (⟨i, rfl⟩ | ⟨b, rfl⟩)
    · exact f_mem_U D F0 F' i
    · exact (UPair D F0 F').smul_mem _ ((UPair D F0 F').sub_mem (f'_mem_U D F0 F' b) (f_mem_U D F0 F' b))
  · exact flag_x_le_pair_span D F0 F'
  · exact second_flag_x_le_pair_span D F0 F'
end Formalism.L2.SG.Pf.Cnt.R3
