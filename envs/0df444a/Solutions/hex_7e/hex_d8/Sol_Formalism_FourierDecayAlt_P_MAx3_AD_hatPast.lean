-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.AD.hatPast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T14:34:31.95349+00:00
-- url     : https://prove2.me/submissions/27753e83-8688-41d4-8fae-2d25e6b48f8a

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
import Theorems.hex_8a.hex_e1.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_admissible_log_derivative
import Theorems.hex_7b.hex_1e.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_Fq_ld
import Theorems.hex_a1.hex_88.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_leib_hat
import Theorems.hex_33.hex_6e.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_span_hat_mul_b
import Theorems.hex_ee.hex_41.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_Ph_HB_mem
import Theorems.hex_cf.hex_30.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_add
import Theorems.hex_1f.hex_08.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPolyS_add
import Theorems.hex_b0.hex_af.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_smul
import Theorems.hex_94.hex_dc.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_smul
import Theorems.hex_d0.hex_b6.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_zero
import Theorems.hex_65.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_add
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul
import Theorems.hex_0d.hex_25.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_add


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.AD
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx2.Jet Formalism.FourierDecayAlt.P.MAx3.L
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r}
variable (hTT : 0 ≤ P.TT) (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hTT hL hLaw
namespace Formalism.FourierDecayAlt.P.MAx3.AD
theorem _root_.solution {X : A P (DQ P)} (hX : X ∈ hatSet P L) {k : ℕ} {z : A P (DQ P)} (hz : z ∈ Z P L k) :
    X * z ∈ Z P L (k + 1) := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨φ, b, v, hφ, hb, hv, hlen, rfl⟩ := hx
    obtain ⟨d, σ, a, ha, e⟩ := leib_hat hTT hL hLaw hX hφ.1
    rw [← mul_assoc, ← mul_assoc, e, Finset.sum_mul, Finset.sum_mul]
    refine Submodule.sum_mem _ fun p _ => ?_
    obtain ⟨ψ, hψ, hψe⟩ := admissible_log_derivative hφ p
    rw [← Fq_ld p hψe]
    have : sc P (DQ P) (Fq P ψ 0) = Ph P ψ := rfl
    rw [this, mul_assoc (Ph P ψ)]
    exact Ph_HB_mem hTT hL hLaw hψ (span_hat_mul_b hTT hL hLaw (Submodule.smul_mem _ _ (ha p)) hb) hv hlen
  | zero => simp
  | add x y _ _ h1 h2 => rw [mul_add]; exact Submodule.add_mem _ h1 h2
  | smul c x _ h1 => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h1
end Formalism.FourierDecayAlt.P.MAx3.AD
