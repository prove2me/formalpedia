-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.measure_joint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:53:35.242664+00:00
-- url     : https://prove2.me/submissions/ca74348c-5d87-4b98-8466-e7ca870e7147

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_c8.hex_af.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_density_measurable
import Theorems.hex_46.hex_68.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_density_lt_top
import Theorems.hex_88.hex_2f.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_wq_nonneg
import Theorems.hex_54.hex_43.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_wq_cont
import Theorems.hex_f8.hex_5f.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_mul
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_a3.hex_4e.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_mul
import Theorems.hex_a3.hex_a6.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_mul
import Theorems.hex_bb.hex_3b.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_mul
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_4d.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_4f.hex_f2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_mul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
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
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx2.Adj MeasureTheory
open scoped ComplexConjugate
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.MA.MeasureJoint := by
  intro k r TT f hf
  have hQ : MeasurableSet (Qset r TT) := (Qset_open r TT).measurableSet
  have e1 : ∫⁻ q, ENNReal.ofReal (‖f q‖ ^ 2) ∂muq k r TT =
      ∫⁻ q : Qp r TT, (fun x => ENNReal.ofReal (‖ext f x‖ ^ 2)) (q : E r) ∂muq k r TT := by
    congr 1; funext q; simp [ext, q.2]
  have e2 : ∫⁻ q, ENNReal.ofReal (‖((Real.sqrt (wq k q.1 TT) : ℝ) : ℂ) * f q‖ ^ 2) ∂mu0 r TT =
      ∫⁻ q : Qp r TT, (fun x => ENNReal.ofReal (‖((Real.sqrt (wq k x TT) : ℝ) : ℂ) * ext f x‖ ^ 2)) (q : E r)
        ∂mu0 r TT := by
    congr 1; funext q; simp [ext, q.2]
  have hm1 : Measurable fun x : E r => dens0 x * ENNReal.ofReal (wq k x TT) :=
    density_measurable.mul (ENNReal.measurable_ofReal.comp (wq_cont k).measurable)
  rw [e1, e2, muq, mu0, lintegral_subtype_comap hQ (fun x => ENNReal.ofReal (‖ext f x‖ ^ 2)),
    lintegral_subtype_comap hQ (fun x => ENNReal.ofReal (‖((Real.sqrt (wq k x TT) : ℝ) : ℂ) * ext f x‖ ^ 2)),
    restrict_withDensity hQ, restrict_withDensity hQ,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ hm1
      (ae_of_all _ fun x => ENNReal.mul_lt_top (density_lt_top x) ENNReal.ofReal_lt_top),
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ density_measurable (ae_of_all _ fun x => density_lt_top x)]
  refine setLIntegral_congr_fun hQ (fun x hx => ?_)
  have hw := wq_nonneg (TT := TT) k hx
  simp only [Pi.mul_apply]
  rw [mul_assoc, ← ENNReal.ofReal_mul hw]
  congr 2
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt hw]
end Formalism.FourierDecayAlt.P
