-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.I4.piece_square_integrable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:03:24.31264+00:00
-- url     : https://prove2.me/submissions/c763793b-02ac-4cce-904b-4e582025bb44

import Mathlib
import Definitions.hex_57.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RhoAntitoneOfInterlacing
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a9.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResidueForm
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_4d.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EnergyEstimateFromParts
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_e0.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelWordsAssemble
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_8d.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ScalarCommuteTransposedRMatrixEntry
import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_c8.hex_7c.Def_Formalism_HermitianCurvature_StatementR
import Definitions.hex_1c.hex_6e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PolyInMul
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Theorems.hex_74.hex_5b.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_Xw_rep
import Theorems.hex_d4.hex_7b.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_lvec_NF
import Theorems.hex_94.hex_61.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_letter_rep
import Theorems.hex_9d.hex_07.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_normal_form_square_integrable
import Theorems.hex_bc.hex_01.Thm_Formalism_FourierDecayAlt_P_analytic_laws


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.I4
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
noncomputable section
variable {P : M.Par} {l : ℕ} {L : LevelData (A P (DQ P)) P.r} {j : M.Ty P → SmQ P.r P.TT}
  {lam : Fin (P.k + 2 * P.r + 1) → ℝ} {α β Lb : ℝ} {Ntot : ℕ}
namespace Formalism.FourierDecayAlt.P.MAx3.I4
theorem _root_.solution (hH : Hyps P l L j lam α β Lb Ntot) (w : List ℝ) (hl : w.length < Ntot) (y : ℂ) (b : Bool)
    (i : Iota P w.length) : ∃ (C : ℝ) (F : Qp P.r P.TT → ℝ), 0 ≤ C ∧ MemLp F 2 (mu0 P.r P.TT) ∧ (∀ q, 0 ≤ F q) ∧
      ∀ q, ‖wordModuleApply P (io (if b then L.Dbi * L.R0 y else L.Di * L.Ahat y)) (Xw P l L (ju P j) w) q i‖ *
        Dabs q ^ (w.length + 1) ≤ C * F q := by
  have hOK := hH.1.1
  have hTTp : 0 < P.TT := mul_pos hOK.T_pos hOK.T'_pos
  have hL := hH.1.2.2.2.1
  have hLaw := Formalism.FourierDecayAlt.P.analytic_laws P.r P.TT hTTp.le
  obtain ⟨𝒳, h1, h2⟩ := Xw_rep hL hLaw l j w
  have h0 : (0 : SlopeTestRemainingChoices (Fin w.length) (A P (DQ P))) ∈ UB L (Fin w.length) := Subalgebra.zero_mem _
  have hrep := letter_rep hL hLaw y y 0 𝒳 j _ h2
  obtain ⟨C, F, hC, hF, hF0, hb⟩ := normal_form_square_integrable hH (by omega) (lvec_NF hL hLaw y y 0 h0 𝒳 h1 (ixOf P (w.length + 1) (b, i)).1)
  refine ⟨C, F, hC, hF, hF0, fun q => ?_⟩
  have e : wordModuleApply P (io (if b then L.Dbi * L.R0 y else L.Di * L.Ahat y)) (Xw P l L (ju P j) w) q i =
      evQ P (actA P (lvec L y y 0 𝒳 (ixOf P (w.length + 1) (b, i)).1) j (ixOf P (w.length + 1) (b, i)).2) q := by
    rw [← hrep q b i]
    cases b
    · rfl
    · simp
  rw [e]
  exact hb _ q
end Formalism.FourierDecayAlt.P.MAx3.I4
