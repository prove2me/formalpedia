-- Prove2me | solution 1 for SoberonConvexBody.radial_integral_formula
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:52:43.600535+00:00
-- url     : https://prove2.me/submissions/ba7c6685-d279-4910-bcd9-7b6de6a9ff22

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Definitions.hex_58.hex_ae.Def_SoberonConvexBody_Cells
import Definitions.hex_dc.hex_1f.Def_SoberonConvexBody_Tensors
import Definitions.hex_2e.hex_23.Def_SoberonConvexBody_FrameGeometry
import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
import Theorems.hex_78.hex_0c.Thm_SoberonConvexBody_radialMeasure_zero
import Theorems.hex_54.hex_b4.Thm_SoberonConvexBody_continuous_angularPerturbation
import Theorems.hex_17.hex_7c.Thm_SoberonConvexBody_norm_coe_unitSphere
import Theorems.hex_4e.hex_9f.Thm_SoberonConvexBody_direction_pos_smul_unitSphere
import Theorems.hex_1b.hex_49.Thm_SoberonConvexBody_norm_pos_smul_unitSphere
import Theorems.hex_9b.hex_dd.Thm_SoberonConvexBody_map_fst_restrict_radialProduct
import Theorems.hex_26.hex_3c.Thm_SoberonConvexBody_SphereGeometry_coordinateReflection_apply
import Theorems.hex_b6.hex_be.Thm_SoberonConvexBody_SphereGeometry_signChange_apply
import Theorems.hex_87.hex_93.Thm_SoberonConvexBody_SphereGeometry_sphere_coordinateReflection_apply
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
import Theorems.hex_56.hex_fa.Thm_SoberonConvexBody_Tensors_IsONFrame_toONBasis_apply
import Theorems.hex_a2.hex_ca.Thm_SoberonConvexBody_Tensors_coordinateVector_apply
import Theorems.hex_77.hex_cb.Thm_SoberonConvexBody_Tensors_inner_coordinateVector_left
import Theorems.hex_65.hex_26.Thm_SoberonConvexBody_Tensors_inner_coordinateVector_right
import Theorems.hex_0d.hex_51.Thm_SoberonConvexBody_Tensors_norm_coordinateVector
import Theorems.hex_b0.hex_e1.Thm_SoberonConvexBody_Walsh4_abs_char
import Theorems.hex_4d.hex_75.Thm_SoberonConvexBody_Walsh4_charZ_empty
import Theorems.hex_2a.hex_38.Thm_SoberonConvexBody_Walsh4_char_empty
import Theorems.hex_bd.hex_12.Thm_SoberonConvexBody_Walsh4_transform_empty
attribute [local simp] SoberonConvexBody.SphereGeometry.coordinateReflection_apply
attribute [local simp] SoberonConvexBody.SphereGeometry.signChange_apply
attribute [local simp] SoberonConvexBody.SphereGeometry.sphere_coordinateReflection_apply
attribute [local simp] SoberonConvexBody.Tensors.A_zero
attribute [local simp] SoberonConvexBody.Tensors.IsONFrame.toONBasis_apply
attribute [local simp] SoberonConvexBody.Tensors.coordinateVector_apply
attribute [local simp] SoberonConvexBody.Tensors.inner_coordinateVector_left
attribute [local simp] SoberonConvexBody.Tensors.inner_coordinateVector_right
attribute [local simp] SoberonConvexBody.Tensors.norm_coordinateVector
attribute [local simp] SoberonConvexBody.Walsh4.abs_char
attribute [local simp] SoberonConvexBody.Walsh4.charZ_empty
attribute [local simp] SoberonConvexBody.Walsh4.char_empty
attribute [local simp] SoberonConvexBody.Walsh4.transform_empty


attribute [local simp] SoberonConvexBody.radialMeasure_zero

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators
namespace SoberonConvexBody
theorem _root_.solution
    (tau eps : ℝ) (g : E4 → ℝ)
    (hg : Measurable g)
    (hangular : ∀ r : ℝ, 0 < r → ∀ u : E4, ‖u‖ = 1 → g (r • u) = g u)
    (hpos : ∀ u : E4, ‖u‖ = 1 → 0 ≤ 1 + eps * angularPerturbation tau u) :
    ∫ x in radialSet tau eps, g x =
      (1/4 : ℝ) * ∫ u : Metric.sphere (0 : E4) 1,
        g u * (1 + eps * angularPerturbation tau u) ∂(volume.toSphere) := by
  let a : Metric.sphere (0 : E4) 1 → ℝ :=
    fun u => 1 + eps * angularPerturbation tau (u : E4)
  let S : Set (Metric.sphere (0 : E4) 1 × Set.Ioi (0 : ℝ)) :=
    {p | (p.2 : ℝ) ^ 4 ≤ a p.1}
  let P : Measure (Metric.sphere (0 : E4) 1 × Set.Ioi (0 : ℝ)) :=
    volume.toSphere.prod (Measure.volumeIoiPow 3)
  have ha : Measurable a :=
    (continuous_const.add (continuous_const.mul
      ((continuous_angularPerturbation tau).comp continuous_subtype_val))).measurable
  have ha_nonneg : ∀ u, 0 ≤ a u := by
    intro u
    exact hpos (u : E4) (norm_coe_unitSphere u)
  have hpow : Measurable fun p : Metric.sphere (0 : E4) 1 × Set.Ioi (0 : ℝ) => (p.2 : ℝ) ^ 4 := by
    fun_prop
  have hS : MeasurableSet S := measurableSet_le hpow (ha.comp measurable_fst)
  have hdir : Measurable direction := by
    unfold direction
    fun_prop
  have hradial : MeasurableSet (radialSet tau eps) := by
    apply measurableSet_le
    · fun_prop
    · exact measurable_const.add
        (measurable_const.mul
          ((continuous_angularPerturbation tau).measurable.comp hdir))
  have hdim : Module.finrank ℝ E4 = 4 := by
    simp [E4]
  have hmem : ∀ p : Metric.sphere (0 : E4) 1 × Set.Ioi (0 : ℝ),
      (↑((homeomorphUnitSphereProd E4).symm p) : E4) ∈ radialSet tau eps ↔ p ∈ S := by
    intro p
    rcases p with ⟨u, r⟩
    simp only [homeomorphUnitSphereProd_symm_apply_coe]
    change ‖(r : ℝ) • (u : E4)‖ ^ 4 ≤
        1 + eps * angularPerturbation tau (direction ((r : ℝ) • (u : E4))) ↔
      (r : ℝ) ^ 4 ≤ a u
    rw [norm_pos_smul_unitSphere, direction_pos_smul_unitSphere]
  have hpush :
      Measure.map Prod.fst (P.restrict S) =
        volume.toSphere.withDensity
          (fun u => (Real.toNNReal (a u / 4) : ENNReal)) := by
    simpa [P, S] using map_fst_restrict_radialProduct a ha ha_nonneg
  calc
    ∫ x in radialSet tau eps, g x
        = ∫ x : ({0}ᶜ : Set E4),
            (radialSet tau eps).indicator g (x : E4)
              ∂(volume.comap (Subtype.val : ({0}ᶜ : Set E4) → E4)) := by
            rw [← integral_indicator hradial,
              integral_subtype_comap (measurableSet_singleton _).compl
                (fun x => (radialSet tau eps).indicator g x),
              restrict_compl_singleton]
    _ = ∫ p : Metric.sphere (0 : E4) 1 × Set.Ioi (0 : ℝ),
          (radialSet tau eps).indicator g
            (↑((homeomorphUnitSphereProd E4).symm p) : E4) ∂P := by
          have hpolar :=
            volume.measurePreserving_homeomorphUnitSphereProd.integral_comp
              (Homeomorph.measurableEmbedding (homeomorphUnitSphereProd E4))
              (fun p : Metric.sphere (0 : E4) 1 × Set.Ioi (0 : ℝ) =>
                (radialSet tau eps).indicator g
                  (↑((homeomorphUnitSphereProd E4).symm p) : E4))
          simpa [P, hdim] using hpolar
    _ = ∫ p in S, g (p.1 : E4) ∂P := by
          rw [← integral_indicator hS]
          apply integral_congr_ae
          filter_upwards with p
          by_cases hp : p ∈ S
          · rw [Set.indicator_of_mem ((hmem p).2 hp)]
            rw [Set.indicator_of_mem hp]
            simpa only [homeomorphUnitSphereProd_symm_apply_coe] using
              hangular (p.2 : ℝ) p.2.property (p.1 : E4)
                (norm_coe_unitSphere p.1)
          · rw [Set.indicator_of_notMem (mt (hmem p).1 hp)]
            rw [Set.indicator_of_notMem hp]
    _ = ∫ u : Metric.sphere (0 : E4) 1,
          g (u : E4) ∂Measure.map Prod.fst (P.restrict S) := by
          exact (integral_map (μ := P.restrict S) measurable_fst.aemeasurable
            (hg.comp measurable_subtype_coe).aestronglyMeasurable).symm
    _ = ∫ u : Metric.sphere (0 : E4) 1,
          g (u : E4) ∂volume.toSphere.withDensity
            (fun u => (Real.toNNReal (a u / 4) : ENNReal)) := by
          rw [hpush]
    _ = ∫ u : Metric.sphere (0 : E4) 1,
          Real.toNNReal (a u / 4) • g (u : E4) ∂volume.toSphere := by
          rw [integral_withDensity_eq_integral_smul]
          measurability
    _ = ∫ u : Metric.sphere (0 : E4) 1,
          (1 / 4 : ℝ) * (g (u : E4) * a u) ∂volume.toSphere := by
          apply integral_congr_ae
          filter_upwards with u
          have hau : 0 ≤ a u := ha_nonneg u
          rw [NNReal.smul_def, Real.coe_toNNReal _ (div_nonneg hau (by norm_num))]
          ring
    _ = (1 / 4 : ℝ) * ∫ u : Metric.sphere (0 : E4) 1,
          g (u : E4) * a u ∂volume.toSphere := by
          rw [integral_const_mul]
    _ = (1 / 4 : ℝ) * ∫ u : Metric.sphere (0 : E4) 1,
          g u * (1 + eps * angularPerturbation tau u) ∂volume.toSphere := by
          simp [a]
end SoberonConvexBody
