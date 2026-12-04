-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.I4.kf_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:46:21.799963+00:00
-- url     : https://prove2.me/submissions/9e3ee3dd-6e9b-4f28-8d9d-05a723907a7c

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
import Theorems.hex_47.hex_69.Thm_Formalism_FourierDecayAlt_P_MAx3_R_xs_real
import Theorems.hex_42.hex_11.Thm_Formalism_FourierDecayAlt_P_MAx3_R_qw_real
import Theorems.hex_b2.hex_f8.Thm_Formalism_FourierDecayAlt_P_MAx3_R_tl_mem
import Theorems.hex_10.hex_d6.Thm_Formalism_FourierDecayAlt_P_MAx3_R_tl_real
import Theorems.hex_9e.hex_a4.Thm_Formalism_FourierDecayAlt_P_MAx3_R_coordinate_real
import Theorems.hex_63.hex_ac.Thm_Formalism_FourierDecayAlt_P_MAx3_R_qC_real
import Theorems.hex_c7.hex_b6.Thm_Formalism_FourierDecayAlt_P_MAx3_R_phR_ne
import Theorems.hex_33.hex_ee.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_phR_cont
import Theorems.hex_91.hex_ea.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_psR_cont
import Theorems.hex_81.hex_80.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_phR_ne
import Theorems.hex_31.hex_0c.Thm_P2M_Formalism_FourierDecayAlt_P_MAx3_I4_ofReal_add_one__2ee9a55bbf34
import Theorems.hex_ee.hex_1b.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_sx_cont
import Theorems.hex_55.hex_2f.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_qp_cont
import Theorems.hex_f8.hex_5f.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_mul
import Theorems.hex_cf.hex_30.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_add
import Theorems.hex_a3.hex_4e.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_mul
import Theorems.hex_1f.hex_08.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPolyS_add
import Theorems.hex_a3.hex_a6.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_mul
import Theorems.hex_bb.hex_3b.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_mul
import Theorems.hex_60.hex_bf.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_coordinate_real
import Theorems.hex_e0.hex_08.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_qC_real
import Theorems.hex_65.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_add
import Theorems.hex_4d.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_0d.hex_25.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_add
import Theorems.hex_4f.hex_f2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_mul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_85.hex_92.Thm_Formalism_FourierDecayAlt_P_Mx8_coordinate_real
import Theorems.hex_35.hex_8b.Thm_Formalism_FourierDecayAlt_P_Mx8_qC_real
import Theorems.hex_be.hex_ea.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_mul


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
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx1.An
noncomputable section
variable {P : M.Par}
namespace Formalism.FourierDecayAlt.P.MAx3.I4
theorem _root_.solution (l : ℕ) (w : List ℝ) (π : M.Ty P) (e : Ix (Fin (w.length + 1))) (Y : ℝ)
    (h : ∀ p ∈ w, Y - p ≠ 0 ∧ Y + 1 - p - 1 ≠ 0 ∧ Y + 1 - p ≠ 0) (hsx : MAx3.R.sx P l π (Y + 1) ≠ 0) :
    ContinuousAt (fun Z : ℝ => (cs (M.x0 P l π) (M.qC P) (MAx3.R.tl w) e *
      (qw (M.qC P) (MAx3.R.tl w) (Z : ℂ) / xs (M.x0 P l π) (MAx3.R.tl w) e ((Z : ℂ) + 1))).re) Y := by
  have e1 : (fun Z : ℝ => (cs (M.x0 P l π) (M.qC P) (MAx3.R.tl w) e *
      (qw (M.qC P) (MAx3.R.tl w) (Z : ℂ) / xs (M.x0 P l π) (MAx3.R.tl w) e ((Z : ℂ) + 1))).re) =
      fun Z : ℝ => (cs (M.x0 P l π) (M.qC P) (MAx3.R.tl w) e *
        (((MAx3.R.qp P Z * MAx3.R.psR (MAx3.R.tl w) Z : ℝ) : ℂ) /
          ((MAx3.R.sx P l π (Z + 1) * MAx3.R.phR (MAx3.R.tl w) e (Z + 1) : ℝ) : ℂ))).re := by
    funext Z
    rw [ofReal_add_one', MAx3.R.qw_real _ _ (MAx3.R.tl_real w), MAx3.R.xs_real _ _ (MAx3.R.tl_real w),
      MAx3.R.coordinate_real, MAx3.R.qC_real]
    push_cast; ring
  rw [e1]
  have hpts : ∀ a ∈ MAx3.R.tl w, ∃ p ∈ w, a.pt.re = p := fun a ha => by
    obtain ⟨p, hp, hpe⟩ := MAx3.R.tl_mem w ha
    exact ⟨p, hp, by rw [hpe, Complex.ofReal_re]⟩
  have hden : MAx3.R.sx P l π (Y + 1) * MAx3.R.phR (MAx3.R.tl w) e (Y + 1) ≠ 0 :=
    mul_ne_zero hsx (phR_ne _ e _ fun a ha => by
      obtain ⟨p, hp, hpe⟩ := hpts a ha; rw [hpe]; exact ⟨(h p hp).2.2, (h p hp).2.1⟩)
  refine Complex.continuous_re.continuousAt.comp (continuousAt_const.mul ?_)
  refine (Complex.continuous_ofReal.continuousAt.comp ?_).div (Complex.continuous_ofReal.continuousAt.comp ?_)
    (by exact_mod_cast hden)
  · exact (qp_cont).continuousAt.mul (psR_cont _ Y fun a ha => by
      obtain ⟨p, hp, hpe⟩ := hpts a ha; rw [hpe]; exact (h p hp).1)
  · have h1 : ContinuousAt (fun Z : ℝ => Z + 1) Y := continuousAt_id.add continuousAt_const
    exact ((sx_cont l π).continuousAt.comp (f := fun Z : ℝ => Z + 1) h1).mul
      ((phR_cont _ e (Y + 1) fun a ha => by
        obtain ⟨p, hp, hpe⟩ := hpts a ha; rw [hpe]; exact (h p hp).2.1).comp (f := fun Z : ℝ => Z + 1) h1)
end Formalism.FourierDecayAlt.P.MAx3.I4
