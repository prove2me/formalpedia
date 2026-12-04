-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LprEx.LprExistB_repFree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T16:02:42.587554+00:00
-- url     : https://prove2.me/submissions/5c712a70-695a-44c3-b74f-c5fc034bdf2d

import Mathlib
import Definitions.hex_09.hex_92.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarLprPfD
import Definitions.hex_18.hex_74.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ScalRelRepFree
import Definitions.hex_12.hex_5d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ScalEquivGen
import Definitions.hex_c6.hex_f6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarLprExistB
import Theorems.hex_be.hex_64.Thm_scalar_rep_free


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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LprEx
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)}
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LprEx
theorem _root_.solution : Formalism.L2.SG.Corank.ScalarRepFree D u u' :=
  scalar_rep_free D u u'
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LprEx
