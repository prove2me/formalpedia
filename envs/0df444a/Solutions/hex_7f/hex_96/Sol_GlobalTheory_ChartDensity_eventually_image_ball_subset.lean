-- Prove2me | solution 1 for GlobalTheory.ChartDensity.eventually_image_ball_subset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:31:02.962107+00:00
-- url     : https://prove2.me/submissions/55cc7e6a-1a50-48fa-b208-46d8b1e9ff71

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_50.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedMatrixSubgroupTheorem
import Definitions.hex_13.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueHaarDensityAtIdentityStatement
import Definitions.hex_b4.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDensityOriginOfAlmostHomogeneous
import Definitions.hex_4f.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DensityInChart
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_65.hex_2b.Thm_GlobalTheory_densHom_tendsto_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.ChartDensity
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
namespace GlobalTheory.ChartDensity
theorem _root_.solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E ≃L[ℝ] V) {δ : ℝ} (hδ : 0 < δ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), L '' Metric.ball 0 (s * r) ⊆ Metric.ball 0 δ := by
  have h : L ⁻¹' Metric.ball 0 δ ∈ 𝓝 (0 : E) :=
    L.continuous.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact Metric.ball_mem_nhds _ hδ)
  obtain ⟨η, hη, h⟩ := Metric.mem_nhds_iff.1 h
  filter_upwards [(densHom_tendsto_mul hs).eventually (Ioo_mem_nhdsGT hη)] with r hr
  exact Set.image_subset_iff.2 ((Metric.ball_subset_ball hr.2.le).trans h)
end GlobalTheory.ChartDensity
