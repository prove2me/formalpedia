-- Prove2me | solution 1 for GlobalTheory.Unfold.Model.tg_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:21:29.327365+00:00
-- url     : https://prove2.me/submissions/633f411b-0ad0-43c0-95d1-394181f72db7

import Mathlib
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_41.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UnitriangularLatticeStabiliserSubFrameAutomorphi
import Theorems.hex_d4.hex_fb.Thm_GlobalTheory_Unfold_Model_gmap_one
import Theorems.hex_dc.hex_51.Thm_GlobalTheory_Unfold_Model_adapt_one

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
variable {X : HidaSetting D} {Y : Full X} {u u' : D.what₂.Word}
namespace GlobalTheory.Unfold.Model
theorem _root_.solution (t : TauC Y u u') : TG (lf D (X.Fu u)) t.frame t t.lam :=
  ⟨1, adapt_one _, adapt_one _, (gmap_one _).symm⟩
end GlobalTheory.Unfold.Model
