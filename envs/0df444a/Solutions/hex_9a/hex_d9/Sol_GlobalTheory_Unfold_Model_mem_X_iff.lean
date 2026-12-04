-- Prove2me | solution 1 for GlobalTheory.Unfold.Model.mem_X_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:30:07.641719+00:00
-- url     : https://prove2.me/submissions/2b2b8cd0-186a-4199-9071-a44290d76442

import Mathlib
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_41.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UnitriangularLatticeStabiliserSubFrameAutomorphi
import Theorems.hex_ae.hex_6b.Thm_GlobalTheory_Unfold_Model_fix_X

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
namespace GlobalTheory.Unfold.Model
theorem _root_.solution {T : D.host.E} (F : LFlag (VS D) D.R.rS T) {h : GV D} (hf : ∀ a, h (frame F a) = frame F a) (x) :
    h x ∈ Xsp F ↔ x ∈ Xsp F := by
  constructor
  · intro hx
    have := fix_X F hf hx
    rw [← h.injective this]; exact hx
  · intro hx; rw [fix_X F hf hx]; exact hx
end GlobalTheory.Unfold.Model
