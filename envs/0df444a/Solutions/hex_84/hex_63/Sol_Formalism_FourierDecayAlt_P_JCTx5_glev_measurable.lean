-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.JCTx5.glev_measurable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:28:11.28648+00:00
-- url     : https://prove2.me/submissions/63784114-46f7-4515-922d-b357d359211c

import Definitions.hex_8b.hex_5d.Def_Formalism_HermitianCurvature_StatementJCT
import Definitions.hex_9a.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvariantOperatorUnderJacquet
import Definitions.hex_f5.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QNFAsm
import Definitions.hex_83.hex_2b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelTransfer_SecondCapelliMinorLevel
import Definitions.hex_d0.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelLiftBasics_LevelGroupUnitaryHermitian
import Definitions.hex_4f.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelImageArithmetic_GlevImageOf
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Theorems.hex_cf.hex_97.Thm_Formalism_FourierDecayAlt_P_JCTx5_glev_closed
import Theorems.hex_b2.hex_2e.Thm_QnRdSkewW_glev_closed
import Theorems.hex_5b.hex_40.Thm_QnYLeibnizW_glev_closed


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
variable {k r' : ℕ}
namespace Formalism.FourierDecayAlt.P.JCTx5
theorem _root_.solution (k r : ℕ) (i : Fin (r + 1)) : @MeasurableSet (Mt k r) _ (Glev k r i) := by
  first
    | exact (glev_closed k r i).measurableSet
    | exact IsClosed.measurableSet (α := Mt k r) (glev_closed k r i)
    | exact @IsClosed.measurableSet (Mt k r) _ _ _ _ (glev_closed k r i)
end Formalism.FourierDecayAlt.P.JCTx5
