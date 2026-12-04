-- Prove2me | solution 1 for GlobalTheory.Unfold.Model.moves_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:20:57.354525+00:00
-- url     : https://prove2.me/submissions/b12f340c-f7ef-4bfb-8790-b1d976188793

import Mathlib
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_41.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UnitriangularLatticeStabiliserSubFrameAutomorphi
import Theorems.hex_4e.hex_70.Thm_P2M_GlobalTheory_Unfold_Model_moves_one__1a10b872d3d1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc
open GlobalTheory GlobalTheory.Unfold GlobalTheory.Unfold.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {T T' : D.host.E} (F : LFlag (VS D) D.R.rS T) (F' : LFlag (VS D) D.R.rS T')
variable {Z : LocDat D} {FP : ∀ p : PlF D, LocNG.FPair (locH Z p) D.R.rS}
namespace GlobalTheory.Unfold.Model
theorem _root_.solution {p : PlF D} (d : LocNG.Datum (FP p)) : LocNG.Datum.Moves 1 d d := moves_one' d
end GlobalTheory.Unfold.Model
