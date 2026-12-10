-- Prove2me | solution 1 for GlobalTheory.FrameOf.classesAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T13:48:06.708541+00:00
-- url     : https://prove2.me/submissions/4d1a3cc3-9176-4078-9484-ed9c486e27f4

import Mathlib
import Definitions.hex_d5.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassesAt
import Definitions.hex_1d.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDoubleClassesRationalLiftFormsLevel
import Theorems.hex_0f.hex_3a.Thm_GlobalTheory_FrameOf_finite_classes_of_pres
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_10.hex_15.Thm_Formalism_L2_SG_Pf_unitaryCongruence_pres


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.L2.Pj GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpFrame GlobalTheory.ExpTie GlobalTheory.FrameOf
open scoped TensorProduct
open GlobalTheory GlobalTheory.FrameOf
namespace GlobalTheory.FrameOf
theorem _root_.solution : ∀ {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts}
    {Y : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y cX} {Csz : ℝ} (p : PtAt ex Csz) (j : Fin D.R.m) (t : p.P.T),
    ClassesAt p j t := by
  intro D L hT Gi Gl Kc Y cX ex Csz p j t
  exact finite_classes_of_pres (p.R.B.L j t).pres
end GlobalTheory.FrameOf
