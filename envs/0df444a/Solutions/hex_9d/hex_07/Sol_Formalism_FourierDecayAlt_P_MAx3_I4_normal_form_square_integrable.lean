-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.I4.normal_form_square_integrable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T14:45:16.940025+00:00
-- url     : https://prove2.me/submissions/1cf0cf7a-12c4-4ffc-8034-9ed5d543ef96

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
import Theorems.hex_f4.hex_32.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_sumT_nonneg
import Theorems.hex_78.hex_f0.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_normal_form_two_bounded
import Theorems.hex_73.hex_01.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_memLp_listsum
import Theorems.hex_b8.hex_d9.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_hat_product_square_integrable
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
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
theorem _root_.solution (hH : Hyps P l L j lam α β Lb Ntot) {n : ℕ} (hn : n ≤ 2 * Ntot + 2) {x : A P (DQ P)}
    (hx : x ∈ NormalFormTwo L (SB L) n n) : ∃ (C : ℝ) (F : Qp P.r P.TT → ℝ), 0 ≤ C ∧ MemLp F 2 (mu0 P.r P.TT) ∧
      (∀ q, 0 ≤ F q) ∧ ∀ π q, ‖evQ P (actA P x j π) q‖ * Dabs q ^ n ≤ C * F q := by
  have hOK := hH.1.1
  have hTTp : 0 < P.TT := mul_pos hOK.T_pos hOK.T'_pos
  have hL := hH.1.2.2.2.1
  have hLaw := Formalism.FourierDecayAlt.P.analytic_laws P.r P.TT hTTp.le
  obtain ⟨C, T, hC, hT, hb⟩ := normal_form_two_bounded hTTp hL hLaw j hx
  exact ⟨C, _, hC, memLp_listsum T _ fun t ht => hat_product_square_integrable hH.2.1 t.1 (by rw [(hT t ht).1]; exact hn) (hT t ht).2 t.2,
    fun q => sumT_nonneg j T q, hb⟩
end Formalism.FourierDecayAlt.P.MAx3.I4
