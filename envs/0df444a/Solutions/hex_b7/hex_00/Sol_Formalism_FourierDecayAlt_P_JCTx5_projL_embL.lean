-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.JCTx5.projL_embL
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T03:13:30.446178+00:00
-- url     : https://prove2.me/submissions/e2e914f5-651c-4289-b3f2-de30d60f87f7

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
theorem _root_.solution (x : Mt k 0) : projL k r' (embL k r' x) = x  := by
  funext p q
  unfold Formalism.FourierDecayAlt.P.JCTx5.projL Formalism.FourierDecayAlt.P.JCTx5.embL ιLev
  have hp := p.isLt
  have hq := q.isLt
  have h1 : r' ≤ (levPos k r' 0 p).val ∧ (levPos k r' 0 p).val < 2 * 0 + k + 1 + r' := by
    show r' ≤ p.val + r' ∧ p.val + r' < 2 * 0 + k + 1 + r'; omega
  have h2 : r' ≤ (levPos k r' 0 q).val ∧ (levPos k r' 0 q).val < 2 * 0 + k + 1 + r' := by
    show r' ≤ q.val + r' ∧ q.val + r' < 2 * 0 + k + 1 + r'; omega
  rw [dif_pos h1, dif_pos h2]
  have e : ∀ (a : Fin (2 * 0 + k + 1)) (h : (levPos k r' 0 a).val - r' < 2 * 0 + k + 1), (⟨(levPos k r' 0 a).val - r', h⟩ : Fin (2 * 0 + k + 1)) = a := by
    intro a h
    refine Fin.ext ?_
    show a.val + r' - r' = a.val
    omega
  rw [e, e]

