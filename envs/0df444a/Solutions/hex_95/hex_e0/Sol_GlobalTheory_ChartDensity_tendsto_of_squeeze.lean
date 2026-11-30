-- Prove2me | solution 1 for GlobalTheory.ChartDensity.tendsto_of_squeeze
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:18:14.448344+00:00
-- url     : https://prove2.me/submissions/27956443-6f66-49ba-9a30-71c2c336be28

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_50.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedMatrixSubgroupTheorem
import Definitions.hex_13.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueHaarDensityAtIdentityStatement
import Definitions.hex_b4.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDensityOriginOfAlmostHomogeneous
import Definitions.hex_4f.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DensityInChart
import Theorems.hex_fa.hex_ea.Thm_GlobalTheory_ChartDensity_exists_eps_lt
import Theorems.hex_89.hex_6b.Thm_GlobalTheory_ChartDensity_exists_eps_gt
import Theorems.hex_63.hex_ae.Thm_GlobalTheory_ChartDensity_upper_of_density
import Theorems.hex_4f.hex_b6.Thm_GlobalTheory_ChartDensity_lower_of_density
import Theorems.hex_5d.hex_54.Thm_GlobalTheory_ChartDensity_image_ball_scale
import Theorems.hex_7f.hex_96.Thm_GlobalTheory_ChartDensity_eventually_image_ball_subset
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_ad.hex_6e.Thm_GlobalTheory_SgInf_Decay_mono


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
    (l ν : Measure V) [l.IsAddHaarMeasure] [IsLocallyFiniteMeasure ν] {c : ℝ≥0∞}
    (hc : Tendsto (fun r : ℝ => ν (Metric.ball 0 r) / l (Metric.ball 0 r)) (𝓝[>] 0) (𝓝 c))
    (H : ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ δ : ℝ, 0 < δ ∧ ∀ x : V, ‖x‖ < δ → ∀ᶠ r in 𝓝[>] (0:ℝ),
      ν (Metric.ball x ((1 - ε) * r)) ≤ ν (Metric.ball 0 r) ∧ ν (Metric.ball 0 r) ≤ ν (Metric.ball x ((1 + ε) * r)))
    (L : E ≃L[ℝ] V) (f : ℝ → ℝ≥0∞)
    (hf : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᶠ r in 𝓝[>] (0:ℝ),
      ν (L '' Metric.ball 0 ((1 - ε) * r)) ≤ f r ∧ f r ≤ ν (L '' Metric.ball 0 ((1 + ε) * r))) :
    Tendsto (fun r : ℝ => f r / l (L '' Metric.ball 0 r)) (𝓝[>] 0) (𝓝 c) := by
  have hl : ∀ᶠ r in 𝓝[>] (0:ℝ), l (L '' Metric.ball 0 r) ≠ 0 ∧ l (L '' Metric.ball 0 r) ≠ ⊤ := by
    filter_upwards [eventually_image_ball_subset L one_pos one_pos, self_mem_nhdsWithin] with r hr hr0
    rw [one_mul] at hr
    refine ⟨((L.toHomeomorph.isOpenMap _ Metric.isOpen_ball).measure_pos l
      ⟨L 0, 0, Metric.mem_ball_self hr0, rfl⟩).ne', ((measure_mono hr).trans_lt measure_ball_lt_top).ne⟩
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨t, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ha
    obtain ⟨δ, hδ, hA⟩ := lower_of_density l ν hc (fun ε h0 h1 => by
      obtain ⟨δ, hδ, h⟩ := H ε h0 h1
      exact ⟨δ, hδ, fun x hx => (h x hx).mono fun r hr => hr.2⟩) t h2
    obtain ⟨ε, e0, e1, hε⟩ := exists_eps_lt (Module.finrank ℝ V) (-1) ENNReal.coe_ne_top h1
    have hs : 0 < 1 - ε := by linarith
    filter_upwards [hl, hf ε e0 e1, eventually_image_ball_subset L hδ hs] with r hr hfr hsub
    refine hε.trans_le ((ENNReal.le_div_iff_mul_le (Or.inl hr.1) (Or.inl hr.2)).2 ?_)
    refine le_trans ?_ ((hA _ hsub).trans hfr.1)
    rw [image_ball_scale l L hs, mul_assoc, show 1 + -1 * ε = 1 - ε by ring]
  · obtain ⟨t, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ha
    obtain ⟨δ, hδ, hA⟩ := upper_of_density l ν hc (fun ε h0 h1 => by
      obtain ⟨δ, hδ, h⟩ := H ε h0 h1
      exact ⟨δ, hδ, fun x hx => (h x hx).mono fun r hr => hr.1⟩) t h1
    obtain ⟨ε, e0, e1, hε⟩ := exists_eps_gt (Module.finrank ℝ V) 1 h2
    have hs : 0 < 1 + ε := by linarith
    filter_upwards [hl, hf ε e0 e1, eventually_image_ball_subset L hδ hs] with r hr hfr hsub
    refine lt_of_le_of_lt ((ENNReal.div_le_iff hr.1 hr.2).2 ?_) hε
    refine (hfr.2.trans (hA _ hsub)).trans ?_
    rw [image_ball_scale l L hs, mul_assoc, one_mul]
end GlobalTheory.ChartDensity
