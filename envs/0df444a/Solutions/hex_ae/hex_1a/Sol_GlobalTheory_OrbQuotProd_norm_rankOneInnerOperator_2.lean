-- Prove2me | solution 2 for GlobalTheory.OrbQuotProd.norm_rankOneInnerOperator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:28:56.077716+00:00
-- url     : https://prove2.me/submissions/a0965df8-f049-433a-93f4-ea07da000f2d

import Definitions.hex_cc.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LocWSOf
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_9a.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacobianCoordinates
import Definitions.hex_55.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHaarMeasureOfSigmaFinite
import Definitions.hex_f5.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NGClosed
import Definitions.hex_7d.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyCut
import Definitions.hex_6b.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RankOneTensors
import Definitions.hex_51.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPlaceFlagUnipotentRadicalIsUnipotentStatement
import Definitions.hex_90.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentSubgroupUJHaarRightInvariantStatement
import Definitions.hex_21.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealOrbitalIntegralHsNormEqProdLocal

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
noncomputable section
open GlobalTheory GlobalTheory.OrbQuotProd
open Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates
namespace GlobalTheory.OrbQuotProd
theorem _root_.solution {V V' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup V']
    [InnerProductSpace ℂ V'] (a : V) (b : V') : ‖Formalism.L2.SG.TermOp.rk1 a b‖ = ‖a‖ * ‖b‖ := by
  unfold Formalism.L2.SG.TermOp.rk1
  rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, mul_comm]
end GlobalTheory.OrbQuotProd
