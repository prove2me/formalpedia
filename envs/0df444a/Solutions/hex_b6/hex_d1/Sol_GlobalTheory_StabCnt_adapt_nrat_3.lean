-- Prove2me | solution 3 for GlobalTheory.StabCnt.adapt_nrat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T05:22:48.782983+00:00
-- url     : https://prove2.me/submissions/b76e1de7-a86f-4206-8699-b077eab6e934

import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_fe.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameAdaptedIsometryOfFixingBothFrames
import Theorems.hex_fe.hex_fe.Thm_GlobalTheory_Unfold_SideEq_nrat_adapt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.StabCnt
open Formalism.L2.SG.Pf
variable {D : D7}
variable {T : D.host.E}
theorem _root_.solution {A : LFlag (VS D) D.R.rS T} {n : GV D} (hn : n ∈ NRat A) : Adapt n A A := by
  first
  | exact (GlobalTheory.Unfold.SideEq.nrat_adapt hn)
  | (intros; exact (GlobalTheory.Unfold.SideEq.nrat_adapt hn))
  | (apply GlobalTheory.Unfold.SideEq.nrat_adapt <;> first | assumption | infer_instance)
