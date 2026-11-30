-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.JCTx5.continuous_projL
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T03:13:29.485645+00:00
-- url     : https://prove2.me/submissions/12117ae5-a144-4732-b261-022432247445

import Definitions.hex_9a.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvariantOperatorUnderJacquet
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_f5.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QNFAsm
import Definitions.hex_8b.hex_5d.Def_Formalism_HermitianCurvature_StatementJCT
import Definitions.hex_4f.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelImageArithmetic_GlevImageOf
import Definitions.hex_d0.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelLiftBasics_LevelGroupUnitaryHermitian
import Definitions.hex_83.hex_2b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelTransfer_SecondCapelliMinorLevel
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.JCTx5 Matrix

theorem aux_cont_iota (k i r' : ℕ) : Continuous fun g : Matrix (Fin (2 * r' + k + 1)) (Fin (2 * r' + k + 1)) ℂ => ιLev k i r' g := by
  refine continuous_matrix (fun p q => ?_)
  unfold ιLev
  split_ifs
  all_goals first
    | exact continuous_const
    | exact continuous_id.matrix_elem _ _
end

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
theorem _root_.solution : Continuous (projL k r')  := by
  refine continuous_pi (fun p => continuous_pi (fun q => ?_))
  unfold Formalism.FourierDecayAlt.P.JCTx5.projL
  exact (continuous_apply _).comp (continuous_apply _)

