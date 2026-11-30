-- Prove2me | solution 1 for NewtonianLipschitz.NewtonianPointSource.accelerationField_fderiv_norm_le_ten_of_clearance
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T03:58:55.654442+00:00
-- url     : https://prove2.me/submissions/76157bf5-7f54-46f6-a914-fd24144c8d62

module
public import Definitions.hex_77.hex_39.Def_NewtonianLipschitz_Derivative
public import Definitions.hex_df.hex_45.Def_NewtonianLipschitz_BaselineBounds
public import Theorems.hex_24.hex_9f.Thm_NewtonianLipschitz_NewtonianPointSource_inverse_cube_parameter_le_of_clearance
public import Theorems.hex_e1.hex_b3.Thm_NewtonianLipschitz_NewtonianPointSource_accelerationField_fderiv_norm_le_cauchy_clearance
public import Theorems.hex_9e.hex_d1.Thm_NewtonianLipschitz_cartesian_norm_le_euclideanRadius
public import Theorems.hex_79.hex_47.Thm_NewtonianLipschitz_euclideanRadius_eq_physical_norm
public import Theorems.hex_2a.hex_04.Thm_NewtonianLipschitz_ofLp_toPhysicalVec3
public import Theorems.hex_a2.hex_de.Thm_NewtonianLipschitz_toPhysicalVec3_apply
public import Theorems.hex_84.hex_d3.Thm_NewtonianLipschitz_toPhysicalVec3_norm_le_three_cartesian_norm
public import Theorems.hex_66.hex_95.Thm_NewtonianLipschitz_toPhysicalVec3_zero
attribute [local simp] NewtonianLipschitz.ofLp_toPhysicalVec3
attribute [local simp] NewtonianLipschitz.toPhysicalVec3_apply
attribute [local simp] NewtonianLipschitz.toPhysicalVec3_zero



set_option autoImplicit true
@[expose] public section
public section
open scoped NNReal Topology InnerProductSpace
open NewtonianLipschitz
namespace NewtonianLipschitz
namespace NewtonianPointSource
theorem _root_.solution
    (c : NewtonianPointSource) (x h : Vec3) (d M : ℝ)
    (hx : x ≠ 0) (hd : 0 < d)
    (hclear : d ≤ euclideanRadius x)
    (hM : c.gravitationalParameter ≤ M) :
    ‖(fderiv ℝ c.accelerationField x) h‖ ≤
      (10 * M / d ^ 3) * ‖h‖ := by
  let r : ℝ := euclideanRadius x
  have hr : 0 < r := lt_of_lt_of_le hd hclear
  have hcoef : 0 ≤ 3 * c.gravitationalParameter / r ^ 5 := by
    exact div_nonneg
      (mul_nonneg (by norm_num) c.gravitationalParameter_nonneg)
      (pow_nonneg (le_of_lt hr) _)
  have hnormx : ‖x‖ ≤ r := cartesian_norm_le_euclideanRadius x
  have hnormh : ‖toPhysicalVec3 h‖ ≤ 3 * ‖h‖ :=
    toPhysicalVec3_norm_le_three_cartesian_norm h
  have hcauchy :
      ‖(fderiv ℝ c.accelerationField x) h‖ ≤
        (c.gravitationalParameter / r ^ 3) * ‖h‖ +
          (3 * c.gravitationalParameter / r ^ 5) *
            (‖toPhysicalVec3 x‖ * ‖toPhysicalVec3 h‖) * ‖x‖ := by
    simpa only [r] using
      c.accelerationField_fderiv_norm_le_cauchy_clearance
        x h r c.gravitationalParameter hx hr le_rfl le_rfl
  have hstep1 :
      (3 * c.gravitationalParameter / r ^ 5) *
          (r * ‖toPhysicalVec3 h‖) * ‖x‖ ≤
        (3 * c.gravitationalParameter / r ^ 5) *
          (r * (3 * ‖h‖)) * ‖x‖ := by
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg x)
    apply mul_le_mul_of_nonneg_left _ hcoef
    exact mul_le_mul_of_nonneg_left hnormh (le_of_lt hr)
  have hstep2 :
      (3 * c.gravitationalParameter / r ^ 5) *
          (r * (3 * ‖h‖)) * ‖x‖ ≤
        (3 * c.gravitationalParameter / r ^ 5) *
          (r * (3 * ‖h‖)) * r := by
    apply mul_le_mul_of_nonneg_left hnormx
    exact mul_nonneg hcoef
      (mul_nonneg (le_of_lt hr)
        (mul_nonneg (by norm_num) (norm_nonneg h)))
  have hcancel :
      (3 * c.gravitationalParameter / r ^ 5) *
          (r * (3 * ‖h‖)) * r =
        (9 * c.gravitationalParameter / r ^ 3) * ‖h‖ := by
    field_simp [ne_of_gt hr]
    ring
  have hexact :
      ‖(fderiv ℝ c.accelerationField x) h‖ ≤
        (10 * c.gravitationalParameter / r ^ 3) * ‖h‖ := by
    calc
      _ ≤ (c.gravitationalParameter / r ^ 3) * ‖h‖ +
          (3 * c.gravitationalParameter / r ^ 5) *
            (‖toPhysicalVec3 x‖ * ‖toPhysicalVec3 h‖) * ‖x‖ := hcauchy
      _ = (c.gravitationalParameter / r ^ 3) * ‖h‖ +
          (3 * c.gravitationalParameter / r ^ 5) *
            (r * ‖toPhysicalVec3 h‖) * ‖x‖ := by
          rw [← euclideanRadius_eq_physical_norm]
      _ ≤ (c.gravitationalParameter / r ^ 3) * ‖h‖ +
          (3 * c.gravitationalParameter / r ^ 5) *
            (r * (3 * ‖h‖)) * ‖x‖ :=
          add_le_add (le_refl _) hstep1
      _ ≤ (c.gravitationalParameter / r ^ 3) * ‖h‖ +
          (3 * c.gravitationalParameter / r ^ 5) *
            (r * (3 * ‖h‖)) * r :=
          add_le_add (le_refl _) hstep2
      _ = (10 * c.gravitationalParameter / r ^ 3) * ‖h‖ := by
          rw [hcancel]
          ring
  have hmu :
      c.gravitationalParameter / r ^ 3 ≤ M / d ^ 3 :=
    c.inverse_cube_parameter_le_of_clearance x d M hd hclear hM
  calc
    ‖(fderiv ℝ c.accelerationField x) h‖ ≤
        (10 * c.gravitationalParameter / r ^ 3) * ‖h‖ := hexact
    _ = (10 * (c.gravitationalParameter / r ^ 3)) * ‖h‖ := by ring
    _ ≤ (10 * (M / d ^ 3)) * ‖h‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmu (by norm_num))
        (norm_nonneg h)
    _ = (10 * M / d ^ 3) * ‖h‖ := by ring
end NewtonianPointSource
end NewtonianLipschitz
