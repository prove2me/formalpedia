-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.OmR.nl_e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:40:56.89332+00:00
-- url     : https://prove2.me/submissions/307b778d-4222-491d-95a0-3f3f2f631640

import Mathlib
import Definitions.hex_a8.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarOmPart
import Definitions.hex_8a.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarNMove
import Definitions.hex_e6.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarOmRepPf
import Theorems.hex_26.hex_55.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_OmR_e_mem_flag
import Theorems.hex_00.hex_04.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_OmR_flag_le_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
open OmP
open Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.OmR
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {Λ : Submodule (𝓞 E) S.V} {T : E} {F : LFlag S r T} {n : S.V ≃ₗ[E] S.V}
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.OmR
theorem _root_.solution (hn : n ∈ NLam Λ F) (i : Fin r) : n (F.fl.e i) - F.fl.e i ∈ Xsp F :=
  flag_le_X F i.1 (hn.2.1 i.1 _ (e_mem_flag F i))
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.OmR
