-- Prove2me | solution 1 for PI.BICNZ.chi_factor_contDiffAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:19:07.80444+00:00
-- url     : https://prove2.me/submissions/2627f110-fe1f-4ab0-8456-0d79d825535c

import Definitions.hex_97.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanCoefficientNonzero_Development
import Definitions.hex_2d.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointnessPolynomiallyBounded
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_0c.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanCoefficientNonzero_Smooth
import Theorems.hex_61.hex_31.Thm_PI_BICNZ_two_le_smooth
import Theorems.hex_79.hex_33.Thm_PI_BICNZ_ofReal_contDiffAt
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_45.hex_b8.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_SUk_mul
import Theorems.hex_39.hex_ed.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_SUk_pow
import Theorems.hex_95.hex_e6.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_mul
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
import Theorems.hex_32.hex_e8.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_pow
import Theorems.hex_e4.hex_e0.Thm_Formalism_QuantumDeterminants_WirtingerDerivatives_two_le_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace
noncomputable section
open PI PI.BICNZ
open Formalism.FourierDecayAlt.B Formalism.QuantumDeterminants Formalism.MainNotions.S.Pv.BetaCut
namespace PI.BICNZ
theorem _root_.solution {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] (D : RealPlaceData k r Wp Wq) (t₀ : ℝ) :
    ContDiffAt ℝ 2 (fun t : ℝ => ((D.χ t * t ^ kap k r : ℝ) : ℂ)) t₀ := ofReal_contDiffAt ((D.χ_smooth.contDiffAt.of_le two_le_smooth).mul ((contDiff_id.pow _).contDiffAt))
end PI.BICNZ
