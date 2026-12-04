-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.R.ctx_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T12:36:44.918891+00:00
-- url     : https://prove2.me/submissions/6a1f43e1-c5a1-44fb-88b6-ff6f84576168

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
import Theorems.hex_af.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx3_R_onBoxes_mem
import Theorems.hex_50.hex_b1.Thm_Formalism_FourierDecayAlt_P_MAx3_R_onBoxes_pairwise
import Theorems.hex_cd.hex_a4.Thm_Formalism_FourierDecayAlt_P_LEx2_onBoxes_mem
import Theorems.hex_4b.hex_6c.Thm_Formalism_FourierDecayAlt_P_boxes_fit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.R
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd Finset
noncomputable section
namespace Formalism.FourierDecayAlt.P.MAx3.R
theorem _root_.solution (P : M.Par) (l : ℕ) (L : R.LevelData (A P (DQ P)) P.r) (j : M.Ty P → SmQ P.r P.TT)
    (lam : Fin (P.k + 2 * P.r + 1) → ℝ) (α β Lb : ℝ) (c : LE.Cut) (Ntot : ℕ)
    (hH : Hyps P l L j lam α β Lb Ntot) (w : List ℝ) (hw : (sysQ P l L j lam α β Lb c Ntot).OnBoxes w)
    (hl : w.length < Ntot) (Y s : ℝ) (hY : Y ∈ ((sysQ P l L j lam α β Lb c Ntot).step w).J)
    (hYs : Y + s ∈ ((sysQ P l L j lam α β Lb c Ntot).step w).J) : Ctx P l α β Lb Ntot w Y s := by
  obtain ⟨⟨hOK, hl1, hlk, _, hu, hu', hαβ, hcut⟩, _, _, _, hrN, hNL, hL2, hn, h6⟩ := hH
  have hBF := Formalism.FourierDecayAlt.P.boxes_fit (sysQ P l L j lam α β Lb c Ntot) hL2 h6
  have hYb : Y ∈ (sysQ P l L j lam α β Lb c Ntot).box w.length := hY
  have hYsb : Y + s ∈ (sysQ P l L j lam α β Lb c Ntot).box w.length := hYs
  have hY' : α + (β - α) / 3 + 2 * (w.length : ℝ) * Lb ≤ Y ∧ Y ≤ α + (β - α) / 3 + 2 * (w.length : ℝ) * Lb + Lb := hY
  have hYs' : α + (β - α) / 3 + 2 * (w.length : ℝ) * Lb ≤ Y + s ∧
      Y + s ≤ α + (β - α) / 3 + 2 * (w.length : ℝ) * Lb + Lb := hYs
  refine ⟨hOK, hl1, hlk, hcut, hαβ, hL2, hNL, by omega, hn, h6, hl, hBF.1 w.length hl hYb, hBF.1 w.length hl hYsb,
    by rw [abs_le]; constructor <;> linarith [hY'.1, hY'.2, hYs'.1, hYs'.2], fun p hp => ?_, fun p hp => ?_,
    onBoxes_pairwise _ hBF.2.1 w hw⟩
  · obtain ⟨a, ha, hpa⟩ := onBoxes_mem _ w hw p hp
    exact hBF.1 a (by show a < Ntot; omega) hpa
  · obtain ⟨a, ha, hpa⟩ := onBoxes_mem _ w hw p hp
    exact ⟨hBF.2.1 a w.length ha p hpa Y hYb, hBF.2.1 a w.length ha p hpa (Y + s) hYsb⟩
end Formalism.FourierDecayAlt.P.MAx3.R
