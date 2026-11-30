-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.JCTx5.xC_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:45:35.063746+00:00
-- url     : https://prove2.me/submissions/a02637b4-862b-4c90-978e-8c14f0ff797b

import Definitions.hex_8b.hex_5d.Def_Formalism_HermitianCurvature_StatementJCT
import Definitions.hex_9a.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvariantOperatorUnderJacquet
import Definitions.hex_f5.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QNFAsm
import Definitions.hex_83.hex_2b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelTransfer_SecondCapelliMinorLevel
import Definitions.hex_d0.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelLiftBasics_LevelGroupUnitaryHermitian
import Definitions.hex_4f.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelImageArithmetic_GlevImageOf
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Theorems.hex_18.hex_e5.Thm_Formalism_FourierDecayAlt_P_JCTx5_cut_facts
import Theorems.hex_7a.hex_8b.Thm_Formalism_FourierDecayAlt_P_JCTx5_gap4
import Theorems.hex_de.hex_b7.Thm_Formalism_FourierDecayAlt_P_JCTx5_rho_bounds
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key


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
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.JCTx5
theorem _root_.solution (hOK : P.OK) (l : ℕ) (hl1 : 1 ≤ l) (hlk : l ≤ P.k) (y : ℝ) (hy : I.OnCut P.u P.u' l y)
    (e : ℝ) (he1 : -1 ≤ e) (he2 : e ≤ 1) (ρ : M.Ty P) : M.xC P ρ ((y + e : ℝ) : ℂ) ≠ 0 := by
  unfold M.xC
  rw [Finset.prod_ne_zero_iff]
  intro i hi
  rw [Finset.mem_Icc] at hi
  have hb := rho_bounds P hOK ρ i hi.1 hi.2
  have hg4 := gap4 P hOK
  unfold M.Par.lo M.Par.hi at hb
  have a1 := le_max_left (P.u (i + 1)) (P.u' (i + 1))
  have a2 := le_max_right (P.u (i + 1)) (P.u' (i + 1))
  have a3 := min_le_left (P.u i) (P.u' i)
  have a4 := min_le_right (P.u i) (P.u' i)
  have key : y + e + M.rho P ρ i ≠ 0 := by
    unfold I.OnCut at hy
    rcases hy with hy | hy
    · exact (cut_facts P.u P.u' P.k l hl1 hlk hg4 y hy).1 i hi.1 hi.2 _
        (by linarith) (by linarith) (by linarith) (by linarith) e he1 he2
    · exact (cut_facts P.u' P.u P.k l hl1 hlk
        (fun j hj1 hj2 => ⟨(hg4 j hj1 hj2).2.1, (hg4 j hj1 hj2).1, (hg4 j hj1 hj2).2.2.2, (hg4 j hj1 hj2).2.2.1⟩)
        y hy).1 i hi.1 hi.2 _ (by linarith) (by linarith) (by linarith) (by linarith) e he1 he2
  intro h0
  apply key
  exact_mod_cast h0
end Formalism.FourierDecayAlt.P.JCTx5
