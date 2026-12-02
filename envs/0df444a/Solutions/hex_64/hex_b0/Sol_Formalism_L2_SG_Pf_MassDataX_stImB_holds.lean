-- Prove2me | solution 1 for Formalism.L2.SG.Pf.MassDataX.stImB_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:39:24.396313+00:00
-- url     : https://prove2.me/submissions/87f55d8a-b9cd-40ff-acb0-264bb0c6e5dd

import Definitions.hex_24.hex_f4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_LocOpenHolds
import Definitions.hex_48.hex_0d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_MassDataIndices
import Definitions.hex_c8.hex_db.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXRed
import Theorems.hex_89.hex_04.Thm_MassDataIdxSteps_stAdaptQ_holds
import Theorems.hex_6d.hex_61.Thm_MassDataIdxSteps_stImB_of_adaptQ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.MassDataX
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets
namespace Formalism.L2.SG.Pf.MassDataX
theorem _root_.solution {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (u : D.what₂.Word) (p : TypX X) :
    MassDataIdxSteps.StImB X u p :=
  MassDataIdxSteps.stImB_of_adaptQ X u p (MassDataIdxSteps.stAdaptQ_holds X hb u p)
end Formalism.L2.SG.Pf.MassDataX
