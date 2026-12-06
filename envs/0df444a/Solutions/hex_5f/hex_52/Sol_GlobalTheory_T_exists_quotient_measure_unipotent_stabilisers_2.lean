-- Prove2me | solution 2 for GlobalTheory.T.exists_quotient_measure_unipotent_stabilisers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T22:22:24.569541+00:00
-- url     : https://prove2.me/submissions/9b639196-a954-4e98-a017-c14cf12fc865

import Mathlib
import Definitions.hex_c9.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsQuotientMeasureUnipotentStabilisers
import Definitions.hex_cc.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LocWSOf
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_9a.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacobianCoordinates
import Definitions.hex_8c.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsQuotientMeasureUnipotentStabilisersStatement
import Theorems.hex_66.hex_48.Thm_GlobalTheory_QuotExist_quot_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2 Formalism.L2.SG.LocWSOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (X : HidaSetting D) (u u' : D.what₂.Word) (γ : X.B.I.Ginf) (μl : ∀ v, Measure (Formalism.REAL.UJ (X.B.I.ε v))), (∀ v, Formalism.L2.SG.RealObj.IsHaarLoc (Formalism.L2.SG.RealObj.StSet (Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.NLoc (X.B.I.ε v) (fun a => rv X.B.I v (X.eR a)) (rv X.B.I v (X.zR u))) (Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.NLoc (X.B.I.ε v) (fun a => rv X.B.I v (X.eR a)) (rv X.B.I v (X.zR u'))) (γ v)) (μl v)) → (∀ v, ∃ νv, Formalism.L2.SG.RealObj.IsQuotLoc (μl v) νv) ∧ ∃ ν, IsQuotMeasS X.B.I (Measure.pi μl) ν := by
  first | exact @GlobalTheory.QuotExist.quot_exists | exact GlobalTheory.QuotExist.quot_exists | (intros; apply GlobalTheory.QuotExist.quot_exists <;> assumption)
end _root_.GlobalTheory.T
