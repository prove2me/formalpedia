-- Prove2me | solution 1 for GlobalTheory.MiS.Check.hypAt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:29:03.609767+00:00
-- url     : https://prove2.me/submissions/56ffd748-8f05-46a9-bbb9-4f8904d48920

import Mathlib
import Definitions.hex_86.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CxTiesOf
import Definitions.hex_b2.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CornerCoordinateAutomatic
import Theorems.hex_cc.hex_5f.Thm_GlobalTheory_MiS_Check_hypAt_iff
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_2c.hex_d3.Thm_Formalism_IndefR_Links_RealDat3_characterisation_of_weak


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mi
open GlobalTheory GlobalTheory.MiS GlobalTheory.MiS.Check
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts}
  {Yd : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Yd cX}
namespace GlobalTheory.MiS.Check
theorem _root_.solution (W : RealPack ex) (hJ : Nonempty (Formalism.L2.SG.JoinSI.JoinSI W.R W.S W.Q)) (hP : RowsHoldDcPt3 W.P)
    (hE : W.Q.Rl.toRealDat.ExAt) (hF : W.Q.FramesEx) : HypAt W :=
  (hypAt_iff W).2 ⟨hJ, hP, RealDat3.characterisation_of_weak W.Q.charW hE, W.Q.frames hF⟩
end GlobalTheory.MiS.Check
