-- Prove2me | solution 1 for CVQKD.Discrete.OpticalTilt.push
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:47:42.605046+00:00
-- url     : https://prove2.me/submissions/988850fe-40d0-4c6b-bfdb-63579b983e07

import Definitions.hex_27.hex_b5.Def_CVQKD_Discrete_Protocol_Density
import Definitions.hex_06.hex_15.Def_CVQKD_Discrete_Protocol_TiltGeometry
import Definitions.hex_8a.hex_b3.Def_CVQKD_Discrete_Protocol_TiltMeasure
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_72.hex_9d.Def_CVQKD_Gaussian_RadialTail
import Definitions.hex_c7.hex_e3.Def_CVQKD_Resolution_MatrixJacobian
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_58.hex_83.Thm_CVQKD_Discrete_OpticalTilt_D_pos
import Theorems.hex_23.hex_54.Thm_CVQKD_Discrete_OpticalTilt_image
import Theorems.hex_af.hex_78.Thm_CVQKD_Resolution_abs_det_matrixSandwichCLM_real

noncomputable section

section
/-! Jacobian on the actual matrix space, including the fourth power in
the invariant density. The image may leave the cutoff. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate InnerProductSpace ENNReal NNReal
  CVQKD.Resolution Matrix.Norms.Elementwise Topology Classical
open MeasureTheory Set Matrix Filter
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.VirtualSymmetry CVQKD.Operator
namespace CVQKD.Discrete

variable (T : OpticalTilt)

private theorem OpticalTilt.det_derivative :
    |T.derivative.det| = (T.u*T.v)^4 := by
  rw [OpticalTilt.derivative, abs_det_matrixSandwichCLM_real, mul_pow]
  simp [bank, Matrix.det_diagonal, Fin.prod_univ_two, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos T.hu, abs_of_pos T.hv]

private theorem OpticalTilt.injective : Function.Injective T.F := by
  have hd : T.derivative.det ≠ 0 := by
    have hu := T.hu
    have hv := T.hv
    apply abs_pos.mp
    rw [T.det_derivative]
    positivity
  intro X Y h
  rw [T.affine, T.affine] at h
  exact (T.derivative.toLinearMap.equivOfDetNeZero hd).injective (add_right_cancel h)

private theorem OpticalTilt.density {n : ℕ} (hn : 4 ≤ n) {X : ParameterMatrix} (hx : X ∈ matrixBall) :
    invariantDensity n X * (T.j X : ℝ≥0∞) =
      ENNReal.ofReal |T.derivative.det| * invariantDensity n (T.F X) := by
  have hd := T.D_pos hx
  have hj := T.J_pos
  have hr := normalizingDeterminant_pos_of_mem hx
  have hr' := normalizingDeterminant_pos_of_mem (T.image hx)
  have hc := CVQKD.Gaussian.aN_nonneg hn
  have he : |T.derivative.det| = 1 / T.J^2 := by
    rw [T.det_derivative, eq_div_iff (by positivity)]
    calc
      _ = ((T.u*T.v)^2 * T.J)^2 := by ring
      _ = _ := by rw [T.J_relation, one_pow]
  unfold invariantDensity OpticalTilt.j
  rw [he, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold OpticalTilt.D
  field_simp
end CVQKD.Discrete
end

/-! Jacobian on the actual matrix space, including the fourth power in
the invariant density. The image may leave the cutoff. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate InnerProductSpace ENNReal NNReal
  CVQKD.Resolution Matrix.Norms.Elementwise Topology Classical
open MeasureTheory Set Matrix Filter
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.VirtualSymmetry CVQKD.Operator
open CVQKD
open CVQKD.Discrete
variable (T : OpticalTilt)
open CVQKD.Discrete.OpticalTilt

theorem solution {n : ℕ} (hn : 4 ≤ n) {S : Set ParameterMatrix}
    (hS : MeasurableSet S) (hin : S ⊆ matrixBall) :
    (((manuscriptMeasure n).restrict S).withDensity
      (fun X => (T.j X : ℝ≥0∞))).map T.F ≤ manuscriptMeasure n := by
  change ((((volume.restrict matrixBall).withDensity (invariantDensity n)).restrict S).withDensity
    (fun X => (T.j X : ℝ≥0∞))).map T.F ≤ (volume.restrict matrixBall).withDensity (invariantDensity n)
  rw [restrict_withDensity hS, Measure.restrict_restrict_of_subset hin]
  have hf := T.continuous.measurable
  have hr : Measurable (invariantDensity n) :=
    (measurable_const.mul (continuous_normalizingDeterminant.measurable.inv.pow_const 4)).ennreal_ofReal
  have hw : Measurable (fun x => (T.j x : ℝ≥0∞)) := T.j_measurable.coe_nnreal_ennreal
  refine Measure.le_iff.mpr fun A hA => ?_
  have hset : MeasurableSet (T.F ⁻¹' A ∩ S) := (hf hA).inter hS
  have hder : ∀ X ∈ T.F ⁻¹' A ∩ S, HasFDerivWithinAt T.F T.derivative (T.F ⁻¹' A ∩ S) X := by
    intro X _
    apply HasFDerivAt.hasFDerivWithinAt
    rw [funext T.affine]
    exact T.derivative.hasFDerivAt.add_const _
  have hvol := lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (f := T.F) (f' := fun _ => T.derivative) volume hset hder T.injective.injOn (invariantDensity n)
  rw [← withDensity_mul _ hr hw, Measure.map_apply hf hA, withDensity_apply _ (hf hA),
    withDensity_apply _ hA, Measure.restrict_restrict (hf hA), Measure.restrict_restrict hA]
  refine le_trans (le_of_eq (Eq.trans (setLIntegral_congr_fun hset ?_) hvol.symm)) ?_
  · intro X hX
    exact T.density hn (hin hX.2)
  · apply lintegral_mono_set
    rintro _ ⟨X,hX,rfl⟩
    exact ⟨hX.1, T.image (hin hX.2)⟩
