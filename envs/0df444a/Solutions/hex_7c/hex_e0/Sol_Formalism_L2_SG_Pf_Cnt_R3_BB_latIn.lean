-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.R3.BB_latIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:20:05.310488+00:00
-- url     : https://prove2.me/submissions/e4a4db78-a066-49fa-8a80-0bbfc7fe2238

import Definitions.hex_72.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MemInvCoeIdeal
import Definitions.hex_21.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SecondFlagXsLeBigBlock
import Theorems.hex_2a.hex_bb.Thm_Formalism_L2_SG_Pf_Cnt_R3_f_mem_MMg
import Theorems.hex_0c.hex_49.Thm_P2M_Formalism_L2_SG_Pf_Cnt_R3_f__mem_MMg_8cb73765513e
import Theorems.hex_58.hex_6a.Thm_Formalism_L2_SG_Pf_Cnt_R3_MMg_le_BB
import Theorems.hex_57.hex_ad.Thm_Formalism_L2_SG_Pf_Cnt_R3_BB_le_U
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_ee.hex_23.Thm_Formalism_L2_SG_Pf_Cnt_R3_XS_fg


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
theorem _root_.solution : IsLatIn (UPair D F0 F') (BB D F0 F') := by
  refine ⟨?_, le_antisymm (Submodule.span_le.2 (BB_le_U D F0 F')) ?_⟩
  · refine Submodule.FG.sup (Submodule.FG.sup ?_ (XS_fg D F0)) (XS_fg D F'.fl)
    exact Submodule.fg_span ((Set.finite_range _).union (Set.finite_range _))
  · rw [UPair, Submodule.span_le]
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact Submodule.subset_span (MMg_le_BB D F0 F' (f_mem_MMg D F0 F' i))
    · exact Submodule.subset_span (MMg_le_BB D F0 F' (f'_mem_MMg D F0 F' i))
end Formalism.L2.SG.Pf.Cnt.R3
