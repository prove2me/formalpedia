-- Prove2me | solution 1 for ModelDimension.GSph.measurable_rowGauss
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:30:09.142624+00:00
-- url     : https://prove2.me/submissions/e34dae7a-0817-4f8a-b5b4-d5183ae11181

import Mathlib
import Definitions.hex_f6.hex_17.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GaussianMatrixMeasurePosFinite
import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_9c.hex_50.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_GaussianSphereMeanIntegral
import Theorems.hex_e6.hex_ac.Thm_ModelDimension_GSph_continuous_rowN
import Theorems.hex_f4.hex_ac.Thm_GroundTheory_Arith_SchemeCoh_CechOrdered_Supp_neg
import Theorems.hex_c8.hex_75.Thm_GroundTheory_Arith_Toric_LowerBound_neg
import Theorems.hex_a6.hex_25.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_ZeroOrHomog_neg_80b7f9aa88b0
import Theorems.hex_62.hex_65.Thm_P2M_GroundTheory_Heights__Heights_SliceCut_measurable_f92e47842fbb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal
open ModelDimension ModelDimension.GSph
noncomputable section
variable {n e : ℕ}
namespace ModelDimension.GSph
theorem _root_.solution (h : HermNorm n) : Measurable (rowGauss (e := e) h) := by
  unfold rowGauss
  refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ?_)
  refine Measurable.neg (Finset.measurable_sum _ fun i _ => ?_)
  exact ((continuous_rowN h i).measurable).pow_const 2
end ModelDimension.GSph
