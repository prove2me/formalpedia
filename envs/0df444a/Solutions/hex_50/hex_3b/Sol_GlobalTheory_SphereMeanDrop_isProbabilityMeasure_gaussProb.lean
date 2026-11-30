-- Prove2me | solution 1 for GlobalTheory.SphereMeanDrop.isProbabilityMeasure_gaussProb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T15:52:25.231007+00:00
-- url     : https://prove2.me/submissions/c7070252-8276-4434-ad3f-1da2b5aed04c

import Mathlib
import Definitions.hex_69.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointHeight
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_ee.hex_be.Def_ReciprocityTheory_SemistableReduction_SJCoreA
import Definitions.hex_3a.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousFirstCoords
import Definitions.hex_7b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurePreservingPolarGaussianProbabilityComplexStatement
import Definitions.hex_07.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianRadialLawProbabilityLogIntegrableMeanStatement
import Definitions.hex_f1.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianFirstCoordsMeasurePreservingStatement
import Definitions.hex_b4.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockSphereProbZeroSetEqZeroStatement
import Definitions.hex_17.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMultiHomogeneousRenameCastLE
import Theorems.hex_db.hex_1a.Thm_GlobalTheory_T_gaussianRadialLawProbability_log_integrable_mean
import Theorems.hex_44.hex_65.Thm_GlobalTheory_T_measurePreserving_polar_gaussianProbabilityComplexSpace
import Theorems.hex_56.hex_c8.Thm_ReciprocityTheory_MultiplicativeHeights_isProbabilityMeasure_sphereProb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SphereMeanDrop
open MeasureTheory Set MvPolynomial ReciprocityTheory.MultiplicativeHeights
namespace GlobalTheory.SphereMeanDrop
theorem _root_.solution {n : ℕ} (hn : 0 < n) : IsProbabilityMeasure (gaussProb n) := by
  have hp := GlobalTheory.T.measurePreserving_polar_gaussianProbabilityComplexSpace n hn
  haveI := (GlobalTheory.T.gaussianRadialLawProbability_log_integrable_mean n hn).1
  haveI : IsProbabilityMeasure (sphereProb n) := isProbabilityMeasure_sphereProb hn
  rw [← hp.map_eq]
  exact Measure.isProbabilityMeasure_map hp.measurable.aemeasurable
end GlobalTheory.SphereMeanDrop
