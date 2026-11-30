-- Prove2me | solution 1 for GlobalTheory.CompactDualQuot.tendsto_gauge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:27:24.599475+00:00
-- url     : https://prove2.me/submissions/96954b50-141a-4c4a-b93b-0a055b3e5c70

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_29.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousMatrixEntryAbsSum
import Definitions.hex_82.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MeasurePreservingGlue
import Definitions.hex_fb.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsBorelSectionUnitaryOrbitQuadric
import Definitions.hex_ae.hex_59.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqEqOfOmegaDensity
import Definitions.hex_aa.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqIsMulRightInvariant
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_95.hex_06.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryExpLieBallComparableEntryGaugeStatement
import Definitions.hex_e7.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TendstoSublevelDensityProdMeasureStatement
import Definitions.hex_95.hex_17.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianNormFibreMeasureEqPolarCoordinatesStatement
import Definitions.hex_84.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuadricPointGaugePolarCoordinatesCompareTangentGStatement
import Definitions.hex_8d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryLieVolumeBallSplitBasisVectorStatement
import Definitions.hex_7f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsTangentBorelSectionQuadricStatement
import Definitions.hex_06.hex_07.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuadricPointGaugeSectionMulBlockCompareStatement
import Definitions.hex_60.hex_46.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUnitaryBlockEmbeddingOntoStabiliserStatement
import Definitions.hex_2d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianNormFibreMeasureFiniteInvariantStatement
import Definitions.hex_24.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvariantMeasureQuadricMulHaarStabilizerStatement
import Definitions.hex_76.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIsOrthogonalComplementIsometryEmbeddingTraStatement
import Definitions.hex_db.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OrthogonalComplementUnitaryEmbeddingConjBlockStatement
import Definitions.hex_77.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PositiveDefiniteUnitSphereMassProofStatement
import Definitions.hex_82.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsCompactMatrixEntryAbsSumSublevel
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_CompactDualQuot_ballU_props
import Theorems.hex_ae.hex_2a.Thm_GlobalTheory_CompactDualQuot_tendsto_div_of_squeeze
import Theorems.hex_99.hex_78.Thm_GlobalTheory_CompactDualUnique_isOmegaLeb_unique
import Theorems.hex_ce.hex_87.Thm_GlobalTheory_T_unitaryExpLieBall_comparable_entryGauge


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompactDualQuot
open MeasureTheory Matrix Filter Topology Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding
open scoped ENNReal NNReal Pointwise
variable {P Q P' Q' : ℕ}
namespace GlobalTheory.CompactDualQuot
theorem _root_.solution {μ : Measure (UpqT P Q)} {c : ℝ≥0∞} (hc : c ≠ ⊤) (h : OmegaDensity μ c)
    {lam : Measure (lieU P Q)} (hl : IsOmegaLeb lam) :
    Tendsto (fun r : ℝ => μ {g | gauge g < r} / lam (ballU P Q r)) (𝓝[>] 0) (𝓝 c) := by
  obtain ⟨lam', h1, h2⟩ := h
  obtain rfl := GlobalTheory.CompactDualUnique.isOmegaLeb_unique h1 hl
  refine tendsto_div_of_squeeze (F := fun r => μ (expBall P Q r)) hc (ballU_props hl).1 h2
    fun t ht => ?_
  filter_upwards [GlobalTheory.T.unitaryExpLieBall_comparable_entryGauge P Q t ht] with r hr using ⟨measure_mono hr.1, measure_mono hr.2⟩
end GlobalTheory.CompactDualQuot
