-- Prove2me | solution 2 for Formalism.L2.SG.Pf.FrameGlobalPatching.patchC_of_full
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T20:46:52.440097+00:00
-- url     : https://prove2.me/submissions/7392c8a9-903e-49a6-8ae5-3dbe05dac84f

import Mathlib
import Definitions.hex_72.hex_6e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocEqOfLocFEq
import Definitions.hex_89.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FrGlobOfFull
import Theorems.hex_a6.hex_f7.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_patchC_of
import Theorems.hex_3e.hex_22.Thm_Formalism_L2_SG_Pf_LocalDenominators_latPatch_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.TermLoc
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (NumberField.RingOfIntegers D.host.E) (VS D).V)}
namespace Formalism.L2.SG.Pf.FrameGlobalPatching
theorem _root_.solution (hL : LocFullC Zd u u' F0 what₂) : PatchC Zd u u' F0 what₂ :=
  patchC_of Formalism.L2.SG.Pf.LocalDenominators.latPatch_holds hL
end Formalism.L2.SG.Pf.FrameGlobalPatching
