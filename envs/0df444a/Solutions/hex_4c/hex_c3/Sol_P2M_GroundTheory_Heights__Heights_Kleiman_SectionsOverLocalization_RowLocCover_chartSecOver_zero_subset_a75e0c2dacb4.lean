-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowLocCover_chartSecOver_zero_subset_a75e0c2dacb4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:44:35.137659+00:00
-- url     : https://prove2.me/submissions/14fa25e3-ad02-46ad-b97a-8b63a1f376e3

import Mathlib
import Definitions.hex_bb.hex_8e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideBis
import Definitions.hex_6a.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerExtra
import Definitions.hex_42.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideMore
import Definitions.hex_9a.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideAlt
import Definitions.hex_04.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AevalNeZeroOfMemCellMon
import Theorems.hex_c3.hex_29.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowLocCover_one_mem_secOver_3ceccf1bf8dd
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
open scoped Pointwise
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver GeneratesOver chartRingOver cellMon)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.RowLocCover
variable {F : Type} [Field F] {K : Type} [Fintype K] {ι : K → Type} {Ω : Type} [Field Ω] [Algebra F Ω]
variable [LinearOrder K] [∀ k, Fintype (ι k)] {y : (Σ k, ι k) → Ω} {k₀ : K} {N : ℕ} (e : ι k₀ ≃ Fin (N + 1))
omit [LinearOrder K]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.RowLocCover
theorem _root_.solution [DecidableEq K] (hGen : ChartSecGen.Statement)
    (hM : IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase F y k₀) (J : Kleiman.Chart (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm)) {z : Ω}
    (hz : z ∈ chartSecOver F y k₀ e 0 J) : z ∈ Kleiman.chartRing F (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm) J := by
  have hG : GeneratesOver F y (0 : K → ℤ) (fun _ : Fin 1 => (1 : Ω)) := by
    intro c _
    refine ⟨fun _ => 1, fun _ => Subalgebra.one_mem _, ?_⟩
    simp
  have h := (hGen F K ι Ω y k₀ N e hM 0 1 (fun _ => 1) (fun _ => one_mem_secOver y)).mp hG J
  rw [← h, SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun] at hz
  obtain ⟨c, rfl⟩ := hz
  refine Subalgebra.sum_mem _ fun j _ => ?_
  rw [Subalgebra.smul_def, smul_eq_mul, mul_one]
  exact (c j).2
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.RowLocCover
