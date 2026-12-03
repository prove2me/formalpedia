-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.JCTx5.capRep_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T06:50:50.900058+00:00
-- url     : https://prove2.me/submissions/22e30070-45d0-4382-9025-95bd3425b251

import Definitions.hex_8b.hex_5d.Def_Formalism_HermitianCurvature_StatementJCT
import Definitions.hex_9a.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvariantOperatorUnderJacquet
import Definitions.hex_f5.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QNFAsm
import Definitions.hex_83.hex_2b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelTransfer_SecondCapelliMinorLevel
import Definitions.hex_d0.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelLiftBasics_LevelGroupUnitaryHermitian
import Definitions.hex_4f.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelImageArithmetic_GlevImageOf
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Theorems.hex_82.hex_19.Thm_Formalism_FourierDecayAlt_P_JCTx5_unitB_lift
import Theorems.hex_87.hex_f4.Thm_Formalism_FourierDecayAlt_P_JCTx5_ecRep_Lz

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.JCTx5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k i r' : ℕ}
variable {Wp : Type*} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp]
namespace Formalism.FourierDecayAlt.P.JCTx5
theorem _root_.solution {m : ℕ} (π0 : Mx k (i + r') → (Wp →L[ℂ] Wp)) (Bs : Fin m → Fin (2 * r' + k + 1) → ℂ)
    (w : ℂ) (v : Wp) :
    capRep k (i + r') π0 (fun c => liftVec k i r' (Bs c)) w v = capRep k r' (fun y => π0 (ιLev k i r' y)) Bs w v := by
  unfold capRep
  have e : (fun a b => EcRep (Hpk k (i + r')) π0 (unitB (Hpk k (i + r')) (fun c => liftVec k i r' (Bs c)) a b)) =
      (fun a b => EcRep (Hpk k r') (fun y => π0 (ιLev k i r' y)) (unitB (Hpk k r') Bs a b)) := by
    funext a b x
    rw [unitB_lift, ecRep_Lz]
  rw [e]
end Formalism.FourierDecayAlt.P.JCTx5
