-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.JCTx6.Link2.budgetAs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:14:24.313163+00:00
-- url     : https://prove2.me/submissions/0ac6672d-3d63-4f3a-8dd5-0ba28cda4e1b

import Mathlib
import Definitions.hex_8b.hex_5d.Def_Formalism_HermitianCurvature_StatementJCT
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_a6.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CorollaryU1Plain
import Definitions.hex_e4.hex_b6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SeminormCompletion
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_e5.hex_a9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComposeDifferentialOperators
import Definitions.hex_fd.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentComposition_Development
import Definitions.hex_cd.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentComposition_DegPderivMul
import Definitions.hex_d5.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentComposition_Expand
import Definitions.hex_6a.hex_ff.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CvRhoOfParts
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_e3.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivativeBoundInBanachSpace
import Definitions.hex_cf.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdditiveCharacterPsi
import Definitions.hex_51.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactlySupportedBanachModel
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_ce.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WirtingerIntegrationByParts
import Definitions.hex_60.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SlicesFiniteRegularityBuilt
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.JCTx6 Formalism.FourierDecayAlt.P.JCTx6.Link2
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants MeasureTheory
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.JCTx6.Link2
theorem _root_.solution (r k N L j : ℕ) (hk : 2 ≤ k) (hL : L ≤ N) (hj : j ≤ r) :
    L * j ≤ 11 * (N * (2 * r + k + 1) ^ 2 + (2 * r + k + 1) ^ 3) + 5 ∧
    (L * j + L * j ^ 2) + j * (L * j) ≤ 11 * (N * (2 * r + k + 1) ^ 2 + (2 * r + k + 1) ^ 3) + 5 ∧
    5 + 3 * (r + 1) * (N + 2) * (2 * r + k + 1) + N * r ≤
      11 * (N * (2 * r + k + 1) ^ 2 + (2 * r + k + 1) ^ 3) + 5 ∧
    (2 * r + k + 1) ^ 3 ≤ 11 * (N * (2 * r + k + 1) ^ 2 + (2 * r + k + 1) ^ 3) + 5 ∧
    1 ≤ N * (2 * r + k + 1) ^ 2 + (2 * r + k + 1) ^ 3 := by
  have hrn : r + 1 ≤ 2 * r + k + 1 := by omega
  have hjn : j ≤ 2 * r + k + 1 := by omega
  have hrn' : r ≤ 2 * r + k + 1 := by omega
  set n := 2 * r + k + 1 with hn_def
  have hn : 1 ≤ n := by omega
  have hnn : n ≤ n ^ 2 := by nlinarith
  have hn23 : n ^ 2 ≤ n ^ 3 := by nlinarith
  have hLj : L * j ≤ N * n := Nat.mul_le_mul hL hjn
  have hLj2 : L * j ^ 2 ≤ N * n ^ 2 := Nat.mul_le_mul hL (Nat.pow_le_pow_left hjn 2)
  have hNn : N * n ≤ N * n ^ 2 := Nat.mul_le_mul_left N hnn
  have hNr : N * r ≤ N * n := Nat.mul_le_mul_left N hrn'
  have h3a : (r + 1) * ((N + 2) * n) ≤ n * ((N + 2) * n) := Nat.mul_le_mul_right ((N + 2) * n) hrn
  have hn3 : 1 ≤ n ^ 3 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
end Formalism.FourierDecayAlt.P.JCTx6.Link2
