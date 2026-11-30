-- Prove2me | solution 1 for NRR.EMP.VariableBody.continuous_cellArea
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:37:01.701008+00:00
-- url     : https://prove2.me/submissions/573e99ff-3dca-4bfb-888f-591db3c97772

import Mathlib
import Definitions.hex_23.hex_4e.Def_NRR_EMP_VariableBody_Basic
import Definitions.hex_30.hex_7e.Def_NRR_EMP_VariableBody_IndicatorStability
import Definitions.hex_c8.hex_94.Def_NRR_EMP_VariableBody_CellAreaContinuity
import Theorems.hex_88.hex_5d.Thm_NRR_EMP_VariableBody_cellSet_measurableSet
import Theorems.hex_2d.hex_9b.Thm_NRR_EMP_VariableBody_cellArea_eq_integral_indicator
import Theorems.hex_f8.hex_3a.Thm_NRR_EMP_VariableBody_norm_cell_indicator_le_parent
import Theorems.hex_ad.hex_b4.Thm_NRR_ConvexSubbody_integrable_parent_indicator
import Theorems.hex_ef.hex_53.Thm_NRR_EMP_VariableBody_tendsto_cell_indicator_ae
import Theorems.hex_ef.hex_c8.Thm_SphereOddDegree_RP_funext


set_option autoImplicit true
open MeasureTheory Filter Topology
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open scoped RealInnerProductSpace
open NRR NRR.EMP NRR.EMP.VariableBody
variable {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ}
namespace NRR.EMP.VariableBody
theorem _root_.solution
    (hA : 0 < A) (i : Fin n) :
    Continuous fun z :
        BodySpace K A × Config n × (Fin n → ℝ) =>
      cellArea hA z.1 z.2.1 z.2.2 i := by
  rw [continuous_iff_continuousAt]
  rintro ⟨C₀, s₀, w₀⟩
  -- Rewrite the area functional as an integral of the cell indicator.
  have hfun :
      (fun z : BodySpace K A × Config n × (Fin n → ℝ) =>
          cellArea hA z.1 z.2.1 z.2.2 i)
        = fun z => ∫ x, (cellSet hA z.1 z.2.1 z.2.2 i).indicator (fun _ => (1 : ℝ)) x ∂volume :=
    funext fun z => cellArea_eq_integral_indicator hA z.1 z.2.1 z.2.2 i
  -- Coordinate projections of the convergent filter.
  have hC : Tendsto (fun z : BodySpace K A × Config n × (Fin n → ℝ) => z.1)
      (𝓝 (C₀, s₀, w₀)) (𝓝 C₀) := continuous_fst.tendsto _
  have hs : Tendsto (fun z : BodySpace K A × Config n × (Fin n → ℝ) => z.2.1)
      (𝓝 (C₀, s₀, w₀)) (𝓝 s₀) := (continuous_fst.comp continuous_snd).tendsto _
  have hw : Tendsto (fun z : BodySpace K A × Config n × (Fin n → ℝ) => z.2.2)
      (𝓝 (C₀, s₀, w₀)) (𝓝 w₀) := (continuous_snd.comp continuous_snd).tendsto _
  -- Dominated convergence with the parent indicator as dominating function.
  have h_dom :
      Tendsto
        (fun z : BodySpace K A × Config n × (Fin n → ℝ) =>
          ∫ x, (cellSet hA z.1 z.2.1 z.2.2 i).indicator (fun _ => (1 : ℝ)) x ∂volume)
        (𝓝 (C₀, s₀, w₀))
        (𝓝 (∫ x, (cellSet hA C₀ s₀ w₀ i).indicator (fun _ => (1 : ℝ)) x ∂volume)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun x => (K : Set Plane).indicator (fun _ => (1 : ℝ)) x) ?_ ?_ ?_ ?_
    · exact Filter.Eventually.of_forall fun z =>
        Measurable.aestronglyMeasurable
          (Measurable.indicator measurable_const (cellSet_measurableSet hA z.1 z.2.1 z.2.2 i))
    · exact Filter.Eventually.of_forall fun z => Filter.Eventually.of_forall fun x =>
        norm_cell_indicator_le_parent hA z.1 z.2.1 z.2.2 i x
    · exact ConvexSubbody.integrable_parent_indicator K
    · exact tendsto_cell_indicator_ae hA hC hs hw i
  rw [ContinuousAt, hfun]
  convert h_dom using 2
  exact cellArea_eq_integral_indicator hA C₀ s₀ w₀ i
end NRR.EMP.VariableBody
