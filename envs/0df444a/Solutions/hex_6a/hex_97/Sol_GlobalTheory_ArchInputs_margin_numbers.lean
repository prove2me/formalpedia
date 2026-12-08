-- Prove2me | solution 1 for GlobalTheory.ArchInputs.margin_numbers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T02:10:15.580871+00:00
-- url     : https://prove2.me/submissions/49c04011-27b9-499d-b20f-6dadb5fb791c

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_17.hex_ec.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfReducedInputs
import Definitions.hex_1f.hex_2c.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LiftIndexPowFourLeDegree
import Definitions.hex_0a.hex_f6.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AdmissibleModuleIffLatticeQuotients
import Definitions.hex_40.hex_b7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_MaximalCuspKernels_KerExistsStatement
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_43.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupBoundPageRows
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_29.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_JInjRdOf
import Definitions.hex_4d.hex_15.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspMulOf
import Definitions.hex_c5.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_CurvNumStatementPf
import Definitions.hex_a7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FirstMinimumInvariantContinuousPosOnFrames
import Definitions.hex_fa.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RunWeightDom
import Definitions.hex_4c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MarginsOfGaps
import Definitions.hex_3c.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsBaseEmbeddingReadingForms
import Definitions.hex_67.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsIsHomogeneousAevalEqZero
import Definitions.hex_d0.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MemSpanCuspReadingsIffComponents
import Definitions.hex_15.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ComponentModelWeightDimensionDictionary
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ValAtAlgebraMap
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.RunIn GlobalTheory.Shares
noncomputable section
open GlobalTheory GlobalTheory.ArchInputs
open ReciprocityTheory.ChartRestriction.G.I2 (phiFD PT)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.ArchInputs
theorem _root_.solution {f r D T u : ℝ} (hf : 1 ≤ f) (hr : 8 ≤ r) (hD : 2 * D = f * (r * (r - 1))) (hT : 11 * D ^ 2 ≤ T)
    (hu0 : 0 ≤ u) (hu : 2 * u ≤ f * r) :
    4 * f * r ^ 2 < 5 * f * r ^ 2 ∧ 5 * f * r ^ 2 + 2 * T < 19 / 5 * T ∧
      (5 * f * r ^ 2) ^ 2 * u + 5 * f * r ^ 2 < 19 / 5 * T + D * (19 / 10 * T) ∧ 2 * r < 19 / 5 * T := by
  have hr0 : 0 < r := by linarith
  have hf0 : 0 < f := by linarith
  have hfr : 0 < f * r := by positivity
  have h1 : 7 * (f * r) ≤ 2 * D := by rw [hD]; nlinarith
  have hD0 : 0 < D := by linarith
  have h2 : f * r ^ 2 ≤ (f * r) ^ 2 := by nlinarith [sq_nonneg r, mul_pos hf0 (pow_pos hr0 2)]
  have h3 : 49 * (f * r) ^ 2 ≤ 4 * D ^ 2 := by nlinarith
  have h4 : 0 < f * r ^ 2 := by positivity
  have h5 : r ≤ f * r ^ 2 := by nlinarith
  have h6 : 5 * r ^ 2 ≤ (r - 1) ^ 3 := by
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 8 := ⟨r - 8, by ring⟩
    have hs : 0 ≤ s := by linarith
    nlinarith [pow_nonneg hs 2, pow_nonneg hs 3]
  have h7 : 5 * r ^ 2 * (f * r) ^ 3 ≤ 8 * D ^ 3 := by
    have : 8 * D ^ 3 = (r - 1) ^ 3 * (f * r) ^ 3 := by
      rw [show 8 * D ^ 3 = (2 * D) ^ 3 by ring, hD]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right h6 (by positivity)
  have h8 : (5 * f * r ^ 2) ^ 2 * (2 * u) ≤ (5 * f * r ^ 2) ^ 2 * (f * r) := mul_le_mul_of_nonneg_left hu (by positivity)
  have h9 : D * (11 * D ^ 2) ≤ D * T := mul_le_mul_of_nonneg_left hT hD0.le
  have h10 : 0 < D ^ 3 := by positivity
  refine ⟨by linarith, by linarith, by nlinarith, by linarith⟩
end GlobalTheory.ArchInputs
