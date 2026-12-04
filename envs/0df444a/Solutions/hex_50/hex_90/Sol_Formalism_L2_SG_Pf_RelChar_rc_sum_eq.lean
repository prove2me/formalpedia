-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RelChar.rc_sum_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:11:42.635277+00:00
-- url     : https://prove2.me/submissions/6c67221e-11c4-407a-85d0-3274cbcc2de0

import Mathlib
import Definitions.hex_7c.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FormTransp
import Definitions.hex_22.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfMain
import Definitions.hex_7a.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfApproxFinal
import Definitions.hex_0b.hex_f0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LinBound
import Definitions.hex_c1.hex_3b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RelCharPf
import Theorems.hex_04.hex_1f.Thm_Formalism_L2_SG_Pf_UnipB_uMat_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.UnipB Formalism.L2.SG.Pf.Unip
open Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Vanish2 Formalism.L2.SG.Pf.Level Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.Vanish
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RelChar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.RelChar
theorem _root_.solution (w : D.what₂.Word) (s : X.B.I.Ginf) (v : InfinitePlace X.B.I.F) :
    ∑ a, rootCoord (X.B.I.ε v) (fun b => rv X.B.I v (X.eR b)) (fun b => rv X.B.I v (X.fR b))
      (rv X.B.I v (X.zR w)) (uMat (s v)) a = lamU X w v (Mv X v s) := by
  unfold lamU rootCoord
  rw [uMat_eq X v s]
end Formalism.L2.SG.Pf.RelChar
