-- Prove2me | solution 1 for GlobalTheory.GlueMove.uus_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:38:48.505878+00:00
-- url     : https://prove2.me/submissions/dbd63ff6-004a-4fcf-8882-a2fd41cc7cdd

import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_d7.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_InVolumesAtOfSWS
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobSet
import Definitions.hex_c4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlueUnimodularLatticeRepsMoveIsometryFrames
import Theorems.hex_fa.hex_92.Thm_GlobalTheory_GlueMove_gmap_span
import Theorems.hex_00.hex_61.Thm_GlobalTheory_GlueMove_gmap_sup
import Theorems.hex_74.hex_76.Thm_GlobalTheory_GlueMove_z_move
import Theorems.hex_fe.hex_d8.Thm_GlobalTheory_GlueMove_xs_move

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.TermLoc Formalism.L2.SG.RowsConc Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.FourierDecayAlt GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.GlueMove
open Formalism.L2.SG.Pf.Cnt
variable {D : D7}
namespace GlobalTheory.GlueMove
theorem _root_.solution {T T' : D.host.E} (F G : LFlag (VS D) D.R.rS T) (F' G' : LFlag (VS D) D.R.rS T') (n : GV D)
    (hG : ∀ a, frame G a = n (frame F a)) (hG' : ∀ a, frame G' a = n (frame F' a)) :
    UUS D G.fl G' = Formalism.HermitianLatticesTheory.gmap n (UUS D F.fl F') := by
  unfold Formalism.L2.SG.Pf.Cnt.UUS
  rw [gmap_sup, gmap_sup, gmap_sup, gmap_span, gmap_span, Set.image_singleton, Set.image_singleton,
    xs_move F G n hG, xs_move F' G' n hG', z_move F G n hG, z_move F' G' n hG']
end GlobalTheory.GlueMove
