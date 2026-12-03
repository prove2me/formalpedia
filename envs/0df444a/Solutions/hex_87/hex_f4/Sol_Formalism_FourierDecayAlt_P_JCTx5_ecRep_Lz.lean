-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.JCTx5.ecRep_Lz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:31:25.478304+00:00
-- url     : https://prove2.me/submissions/f9820d15-2a09-43c8-86df-55985c2024d2

import Definitions.hex_8b.hex_5d.Def_Formalism_HermitianCurvature_StatementJCT
import Definitions.hex_9a.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvariantOperatorUnderJacquet
import Definitions.hex_f5.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QNFAsm
import Definitions.hex_83.hex_2b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelTransfer_SecondCapelliMinorLevel
import Definitions.hex_d0.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelLiftBasics_LevelGroupUnitaryHermitian
import Definitions.hex_4f.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelImageArithmetic_GlevImageOf
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Theorems.hex_19.hex_a2.Thm_Formalism_FourierDecayAlt_P_JCTx5_hpart1_Lz
import Theorems.hex_3c.hex_54.Thm_Formalism_FourierDecayAlt_P_JCTx5_hpart2_Lz
import Theorems.hex_e5.hex_c4.Thm_Formalism_FourierDecayAlt_P_JCTx5_dRep_Lz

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
theorem _root_.solution (π0 : Mx k (i + r') → (Wp →L[ℂ] Wp)) (Z : Matrix (Fin (2 * r' + k + 1)) (Fin (2 * r' + k + 1)) ℂ)
    (v : Wp) : EcRep (Hpk k (i + r')) π0 (PIQnLT.Lz k i r' Z) v =
      EcRep (Hpk k r') (fun y => π0 (ιLev k i r' y)) Z v := by
  unfold EcRep
  rw [hpart1_Lz, hpart2_Lz, dRep_Lz, dRep_Lz]
end Formalism.FourierDecayAlt.P.JCTx5
