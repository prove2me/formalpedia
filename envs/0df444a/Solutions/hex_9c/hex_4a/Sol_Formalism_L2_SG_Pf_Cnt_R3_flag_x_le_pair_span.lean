-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.R3.flag_x_le_pair_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:50:56.232161+00:00
-- url     : https://prove2.me/submissions/f9df7709-131c-40db-ba40-895cb6f23fe3

import Definitions.hex_72.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MemInvCoeIdeal
import Definitions.hex_21.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SecondFlagXsLeBigBlock
import Theorems.hex_20.hex_5b.Thm_Formalism_L2_SG_Pf_Cnt_R3_f_mem_U
import Theorems.hex_62.hex_2f.Thm_Formalism_L2_SG_Pf_Cnt_R3_fvec_cast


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
theorem _root_.solution : F0.X ≤ UPair D F0 F' := by
  rw [FlagG.X, Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  rw [← fvec_cast]; exact f_mem_U D F0 F' _
end Formalism.L2.SG.Pf.Cnt.R3
