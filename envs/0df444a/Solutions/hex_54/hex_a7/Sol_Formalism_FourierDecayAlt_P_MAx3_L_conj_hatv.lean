-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.L.conj_hatv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T14:02:48.82484+00:00
-- url     : https://prove2.me/submissions/75bb2ef6-0072-4c89-ba9a-04a68ecc1ffa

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
import Theorems.hex_c5.hex_5d.Thm_Formalism_FourierDecayAlt_P_MAx3_G_pP_Gpow
import Theorems.hex_e3.hex_e1.Thm_Formalism_FourierDecayAlt_P_MAx3_G_pbP_Gpow
import Theorems.hex_ef.hex_e4.Thm_Formalism_FourierDecayAlt_P_MAx3_G_nab_Gpow
import Theorems.hex_d1.hex_8e.Thm_Formalism_FourierDecayAlt_P_MAx3_G_nabs_Gpow
import Theorems.hex_99.hex_41.Thm_Formalism_FourierDecayAlt_P_MAx3_G_sc_add
import Theorems.hex_08.hex_3d.Thm_Formalism_FourierDecayAlt_P_MAx3_G_sc_diag
import Theorems.hex_12.hex_82.Thm_Formalism_FourierDecayAlt_P_MAx3_G_alg_diag
import Theorems.hex_85.hex_18.Thm_Formalism_FourierDecayAlt_P_MAx3_G_alg_sc
import Theorems.hex_ac.hex_e1.Thm_Formalism_FourierDecayAlt_P_MAx3_G_Gs_mul_neg
import Theorems.hex_0a.hex_81.Thm_Formalism_FourierDecayAlt_P_MAx3_G_Gs_neg_mul
import Theorems.hex_c9.hex_18.Thm_Formalism_FourierDecayAlt_P_MAx3_G_fns_comm
import Theorems.hex_f8.hex_03.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_sc_mul
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_56.hex_66.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_sc_mul
import Theorems.hex_9d.hex_9c.Thm_Formalism_FourierDecayAlt_P_MAx1_hgi
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_c5.hex_4b.Thm_Formalism_FourierDecayAlt_P_Mx5_sc_mul
import Theorems.hex_eb.hex_66.Thm_Formalism_FourierDecayAlt_P_Mx6_sc_mul
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_bc.hex_01.Thm_Formalism_FourierDecayAlt_P_analytic_laws
import Theorems.hex_7a.hex_2e.Thm_Formalism_FourierDecayAlt_P_gaugeConjugation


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.L
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx2.Jet Formalism.FourierDecayAlt.P.MAx3.G
noncomputable section
variable {P : M.Par} (hTT : 0 ≤ P.TT) {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L)
include hTT hL
namespace Formalism.FourierDecayAlt.P.MAx3.L
theorem _root_.solution (s : ℝ) (Y : ℂ) :
    Gs P (-s) * L.Ahatv Y * Gs P s = L.Ahatv (Y - s) ∧ Gs P (-s) * L.R0v Y * Gs P s = L.R0v (Y - s) := by
  have hLaw := Formalism.FourierDecayAlt.P.analytic_laws P.r P.TT hTT
  have hL' := hL
  obtain ⟨hp, hpb, hc, hci, hcb, hcbi, hz, hzi, hzb, hzbi, hg, hgi, hn, hns, -⟩ := hL'
  have hpr : ∀ l, L.p l * Gs P s = Gs P s * L.p l + algebraMap ℂ (A P (DQ P)) (s : ℂ) * Gs P s := by
    intro l
    rw [hp]
    show sc P (DQ P) ((DQ P).pP l) * Gs P s = Gs P s * sc P (DQ P) ((DQ P).pP l) + _
    rw [Gs, alg_sc, sc_mul, sc_mul, sc_mul, sc_add, pP_Gpow hLaw]
  have hpbr : ∀ l, L.pb l * Gs P s = Gs P s * L.pb l + algebraMap ℂ (A P (DQ P)) (s : ℂ) * Gs P s := by
    intro l
    rw [hpb]
    show sc P (DQ P) ((DQ P).pbP l) * Gs P s = Gs P s * sc P (DQ P) ((DQ P).pbP l) + _
    rw [Gs, alg_sc, sc_mul, sc_mul, sc_mul, sc_add, pbP_Gpow hLaw]
  have hnr : L.nab * Gs P s = Gs P s * L.nab + algebraMap ℂ (A P (DQ P)) (s : ℂ) * (L.ζb * L.GGi * Gs P s) := by
    rw [hn, hzb, hgi]
    simp only [nabA, zbA, ggiA, Gs, sc_diag, alg_diag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_add]
    congr 1; funext π
    exact nab_Gpow hLaw s (M.aC P π)
  have hnsr : L.nabs * Gs P s = Gs P s * L.nabs - algebraMap ℂ (A P (DQ P)) (s : ℂ) * (L.ζ * L.GGi * Gs P s) := by
    rw [hns, hz, hgi]
    simp only [nabsA, zA, ggiA, Gs, sc_diag, alg_diag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_sub]
    congr 1; funext π
    exact nabs_Gpow hLaw s (M.aC P π)
  have h := Formalism.FourierDecayAlt.P.gaugeConjugation (A P (DQ P)) P.r L (s : ℂ) (Gs P s) (Gs P (-s)) (Gs_mul_neg P s)
    (Gs_neg_mul P s) (fns_comm hTT hL s) hpr hpbr hnr hnsr Y
  exact ⟨h.2.2.1, h.2.2.2⟩
end Formalism.FourierDecayAlt.P.MAx3.L
