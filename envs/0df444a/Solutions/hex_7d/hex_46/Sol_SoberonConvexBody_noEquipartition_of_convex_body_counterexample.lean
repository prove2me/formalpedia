-- Prove2me | solution 1 for SoberonConvexBody.noEquipartition_of_convex_body_counterexample
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:14:37.312939+00:00
-- url     : https://prove2.me/submissions/4e1e3814-55df-4276-9da9-4adbd87acca3

import Definitions.hex_30.hex_c9.Def_SoberonConvexBody_Main
import Definitions.hex_2d.hex_b3.Def_SoberonConvexBody_ComparatorBridge
import Theorems.hex_7b.hex_e7.Thm_SoberonConvexBody_BallCompactness_cfg_param
import Theorems.hex_7e.hex_19.Thm_SoberonConvexBody_BallReflection_reflection_apply
import Theorems.hex_ff.hex_7e.Thm_SoberonConvexBody_Cells_measurableSet_cell
import Theorems.hex_fd.hex_e9.Thm_SoberonConvexBody_Ellipsoid_ambientCharacter_sphere
import Theorems.hex_fd.hex_3e.Thm_SoberonConvexBody_NearIdentity_equivalence_apply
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
import Theorems.hex_f8.hex_34.Thm_SoberonConvexBody_angularPerturbation_zero
import Theorems.hex_a9.hex_65.Thm_SoberonConvexBody_direction_zero
import Theorems.hex_78.hex_0c.Thm_SoberonConvexBody_radialMeasure_zero
attribute [local simp] SoberonConvexBody.BallCompactness.cfg_param
attribute [local simp] SoberonConvexBody.BallReflection.reflection_apply
attribute [local simp] SoberonConvexBody.Ellipsoid.ambientCharacter_sphere
attribute [local simp] SoberonConvexBody.NearIdentity.equivalence_apply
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
attribute [local simp] SoberonConvexBody.angularPerturbation_zero
attribute [local simp] SoberonConvexBody.direction_zero
attribute [local simp] SoberonConvexBody.radialMeasure_zero


section
noncomputable section
namespace SoberonConvexBody
open Set Real MeasureTheory
private theorem normalizedCfg_unit
    (u : Fin 4 → E4) (t : Fin 4 → ℝ) (hu : ∀ i, u i ≠ 0) :
    UnitCfg (normalizedCfg u t) := by
  intro i
  have hn : 0 < ‖u i‖ := norm_pos_iff.mpr (hu i)
  change ‖(‖u i‖)⁻¹ • u i‖ = 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  field_simp [hn.ne']
private theorem normalized_positive_iff
    (u : Fin 4 → E4) (t : Fin 4 → ℝ) (hu : ∀ i, u i ≠ 0)
    (i : Fin 4) (x : E4) :
    (normalizedCfg u t).offset i ≤ inner ℝ x ((normalizedCfg u t).normal i) ↔
      t i ≤ inner ℝ x (u i) := by
  have hn : 0 < ‖u i‖ := norm_pos_iff.mpr (hu i)
  change t i / ‖u i‖ ≤ inner ℝ x ((‖u i‖)⁻¹ • u i) ↔ _
  rw [real_inner_smul_right]
  rw [show (‖u i‖)⁻¹ * inner ℝ x (u i) = inner ℝ x (u i) / ‖u i‖ by
    rw [div_eq_mul_inv]
    ring]
  exact div_le_div_iff_of_pos_right hn
private theorem normalized_negative_iff
    (u : Fin 4 → E4) (t : Fin 4 → ℝ) (hu : ∀ i, u i ≠ 0)
    (i : Fin 4) (x : E4) :
    inner ℝ x ((normalizedCfg u t).normal i) < (normalizedCfg u t).offset i ↔
      inner ℝ x (u i) < t i := by
  have hn : 0 < ‖u i‖ := norm_pos_iff.mpr (hu i)
  change inner ℝ x ((‖u i‖)⁻¹ • u i) < t i / ‖u i‖ ↔ _
  rw [real_inner_smul_right]
  rw [show (‖u i‖)⁻¹ * inner ℝ x (u i) = inner ℝ x (u i) / ‖u i‖ by
    rw [div_eq_mul_inv]
    ring]
  exact div_lt_div_iff_of_pos_right hn
private theorem normalized_cell_eq
    (u : Fin 4 → E4) (t : Fin 4 → ℝ) (hu : ∀ i, u i ≠ 0)
    (s : Fin 4 → Bool) :
    Cells.cell (normalizedCfg u t) s = rawCell u t s := by
  ext x
  simp only [Cells.cell, rawCell, Set.mem_ofPred_eq]
  constructor
  · intro hx i
    have hi := congrFun hx i
    cases hsi : s i with
    | false =>
        have hlt :
            inner ℝ x ((normalizedCfg u t).normal i) <
              (normalizedCfg u t).offset i := by
          simpa [Cells.pattern, hsi] using hi
        simpa [hsi] using (normalized_negative_iff u t hu i x).mp hlt
    | true =>
        have hle :
            (normalizedCfg u t).offset i ≤
              inner ℝ x ((normalizedCfg u t).normal i) := by
          simpa [Cells.pattern, hsi] using hi
        simpa [hsi] using (normalized_positive_iff u t hu i x).mp hle
  · intro hx
    ext i
    cases hsi : s i with
    | false =>
        have hlt := (hx i)
        rw [hsi] at hlt
        dsimp at hlt
        have hlt' := (normalized_negative_iff u t hu i x).mpr hlt
        simpa [Cells.pattern, hsi] using hlt'
    | true =>
        have hle := (hx i)
        rw [hsi] at hle
        dsimp at hle
        have hle' := (normalized_positive_iff u t hu i x).mpr hle
        simpa [Cells.pattern, hsi] using hle'
private theorem volume_real_pos_of_interior_nonempty
    (K : ConvexBody E4) (hK : (interior (K : Set E4)).Nonempty) :
    0 < volume.real (K : Set E4) := by
  have hinterior : 0 < volume (interior (K : Set E4)) :=
    isOpen_interior.measure_pos volume hK
  have hpositive : 0 < volume (K : Set E4) :=
    lt_of_lt_of_le hinterior (measure_mono interior_subset)
  have hfinite : volume (K : Set E4) ≠ ⊤ :=
    ne_of_lt K.isCompact.measure_lt_top
  exact ENNReal.toReal_pos hpositive.ne' hfinite
end SoberonConvexBody
end
end

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
namespace SoberonConvexBody
theorem _root_.solution
    (K : ConvexBody E4) (hKint : (interior (K : Set E4)).Nonempty)
    (hno : NoEquipartition (K : Set E4))
    (u : Fin 4 → E4) (t : Fin 4 → ℝ) :
    ¬ (∀ s : Fin 4 → Bool,
        volume.real ((K : Set E4) ∩
          {x | ∀ i, if s i = true then t i ≤ inner ℝ x (u i)
                    else inner ℝ x (u i) < t i}) =
          volume.real (K : Set E4) / 16) := by
  intro hcells
  have hcells' : ∀ s,
      volume.real ((K : Set E4) ∩ rawCell u t s) =
        volume.real (K : Set E4) / 16 := by
    intro s
    simpa [rawCell] using hcells s
  by_cases hu : ∀ i, u i ≠ 0
  · let c : HyperplaneCfg := normalizedCfg u t
    have hc : UnitCfg c := by
      simpa [c] using normalizedCfg_unit u t hu
    apply hno c hc
    intro s
    have hcell : Cells.cell c s = rawCell u t s := by
      simpa [c] using normalized_cell_eq u t hu s
    have hmeas : MeasurableSet (rawCell u t s) := by
      rw [← hcell]
      exact Cells.measurableSet_cell c s
    calc
      Cells.cellMass (volume.restrict (K : Set E4)) c s
          = volume.real ((K : Set E4) ∩ rawCell u t s) := by
              rw [Cells.cellMass, hcell, measureReal_restrict_apply hmeas, Set.inter_comm]
      _ = volume.real (K : Set E4) / 16 := hcells' s
      _ = (volume.restrict (K : Set E4)).real Set.univ / 16 := by
            simp [Measure.real, Measure.restrict_apply]
  · push Not at hu
    rcases hu with ⟨i, hi⟩
    have hvol : 0 < volume.real (K : Set E4) :=
      volume_real_pos_of_interior_nonempty K hKint
    by_cases ht : t i ≤ 0
    · let s : Fin 4 → Bool := fun _ => false
      have hempty : rawCell u t s = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        have hxi := hx i
        have hlt : (0 : ℝ) < t i := by
          simpa [rawCell, s, hi] using hxi
        exact (not_lt_of_ge ht) hlt
      have hs := hcells' s
      rw [hempty] at hs
      simp at hs
      nlinarith
    · have htpos : 0 < t i := lt_of_not_ge ht
      let s : Fin 4 → Bool := fun _ => true
      have hempty : rawCell u t s = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        have hxi := hx i
        have hle : t i ≤ (0 : ℝ) := by
          simpa [rawCell, s, hi] using hxi
        exact (not_le_of_gt htpos) hle
      have hs := hcells' s
      rw [hempty] at hs
      simp at hs
      nlinarith
end SoberonConvexBody
