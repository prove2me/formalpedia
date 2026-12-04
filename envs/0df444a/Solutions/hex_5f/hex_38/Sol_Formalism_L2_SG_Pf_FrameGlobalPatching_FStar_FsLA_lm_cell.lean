-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLA.lm_cell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T15:19:46.723515+00:00
-- url     : https://prove2.me/submissions/1e51c662-7317-416e-9a57-622439dabef3

import Mathlib
import Definitions.hex_2d.hex_14.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarFrame
import Definitions.hex_ee.hex_39.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarMinors
import Theorems.hex_00.hex_0b.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_FsLA_lm_zhatOM
import Theorems.hex_7e.hex_c9.Thm_Formalism_L2_SG_Pf_leadMinor_uni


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
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLA
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLA
theorem _root_.solution {r : ℕ} (X : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (w : Point E (r + 1))
    (h : IsInCell (ZhatOM X) w) (l : ℕ) :
    leadMinorE X l * leadMinorE (ZhatOM (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) E)) l = leadMinorE (ptMat w) l := by
  obtain ⟨L, U, hL, hU, hX⟩ := h
  rw [← lm_zhatOM, hX]
  exact Formalism.L2.SG.Pf.leadMinor_uni L (ptMat w) U (fun a c h => (hL a c).1 h) (fun a => (hL a a).2 rfl)
    (fun d b h => (hU d b).1 h) (fun b => (hU b b).2 rfl) l
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLA
