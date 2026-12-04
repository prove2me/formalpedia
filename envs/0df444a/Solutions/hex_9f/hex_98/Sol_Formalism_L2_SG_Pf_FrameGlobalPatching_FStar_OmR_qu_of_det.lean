-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.OmR.qu_of_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:33:15.872646+00:00
-- url     : https://prove2.me/submissions/4031ec29-5c64-45d3-aedc-eab488dee7cb

import Mathlib
import Definitions.hex_a8.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarOmPart
import Definitions.hex_8a.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarNMove
import Definitions.hex_e6.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarOmRepPf
import Theorems.hex_ec.hex_98.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_OmP_eq_zero_of_orth
import Theorems.hex_33.hex_b6.Thm_PI_ScalarPairDr_W_eq_zero_of_orth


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
variable {Λ : Submodule (𝓞 E) S.V} {T T' : E} (F : LFlag S r T)
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.OmR
theorem _root_.solution (F₁ : LFlag S r T') (h : (Zhat F.fl F₁.fl).det ≠ 0) : QU F F₁ :=
  fun _ hd h0 => eq_zero_of_orth F.fl F₁.fl h hd h0
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.OmR
