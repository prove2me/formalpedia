-- Prove2me | solution 1 for Eden.fderiv_planarEvolution_radialFrame
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T14:31:58.913369+00:00
-- url     : https://prove2.me/submissions/b906dc61-f01b-41c9-9f47-2da048df8d40

import Definitions.hex_bc.hex_e8.Def_Eden_PlanarVectorField
import Definitions.hex_67.hex_18.Def_Eden_DerivativeFrames
import Definitions.hex_e1.hex_3e.Def_Eden_PlanarDerivative
import Theorems.hex_b0.hex_c0.Thm_Eden_fderiv_planarEvolution_apply
import Theorems.hex_23.hex_b0.Thm_Eden_planarDiagonal_apply
import Theorems.hex_43.hex_df.Thm_Eden_amplitudeSq_at_zero
import Theorems.hex_38.hex_66.Thm_Eden_amplitudeSq_zero_time
import Theorems.hex_04.hex_e7.Thm_Eden_blockRotation_apply
import Theorems.hex_91.hex_f6.Thm_Eden_evolution_zero_time
import Theorems.hex_35.hex_2d.Thm_Eden_planarAmplitude_zero_time
import Theorems.hex_1d.hex_8f.Thm_Eden_planarDerivativeX_on_radialFrame
import Theorems.hex_81.hex_24.Thm_Eden_planarDerivativeY_on_radialFrame
import Theorems.hex_43.hex_fa.Thm_Eden_planarX_origin
import Theorems.hex_30.hex_89.Thm_Eden_planarX_zero_time
import Theorems.hex_67.hex_15.Thm_Eden_planarY_origin
import Theorems.hex_b6.hex_92.Thm_Eden_planarY_zero_time
import Theorems.hex_2c.hex_0d.Thm_Eden_radialAmplitude_zero_time
import Theorems.hex_16.hex_48.Thm_Eden_radialDiscriminant_at_two
import Theorems.hex_d7.hex_12.Thm_Eden_radialDiscriminant_at_zero
import Theorems.hex_2c.hex_e1.Thm_Eden_radialDiscriminant_zero_time
import Theorems.hex_c2.hex_20.Thm_Eden_radius_mul_radialCos
import Theorems.hex_31.hex_45.Thm_Eden_radius_mul_radialSin
import Theorems.hex_4f.hex_a4.Thm_Eden_squaredRadiusEvolution_at_one
import Theorems.hex_3f.hex_44.Thm_Eden_squaredRadiusEvolution_at_two
import Theorems.hex_0a.hex_3b.Thm_Eden_squaredRadiusEvolution_at_zero
import Theorems.hex_d0.hex_b4.Thm_Eden_squaredRadiusEvolution_zero_time
attribute [local simp] Eden.amplitudeSq_at_zero
attribute [local simp] Eden.amplitudeSq_zero_time
attribute [local simp] Eden.blockRotation_apply
attribute [local simp] Eden.evolution_zero_time
attribute [local simp] Eden.planarAmplitude_zero_time
attribute [local simp] Eden.planarX_origin
attribute [local simp] Eden.planarX_zero_time
attribute [local simp] Eden.planarY_origin
attribute [local simp] Eden.planarY_zero_time
attribute [local simp] Eden.radialAmplitude_zero_time
attribute [local simp] Eden.radialDiscriminant_at_two
attribute [local simp] Eden.radialDiscriminant_at_zero
attribute [local simp] Eden.radialDiscriminant_zero_time
attribute [local simp] Eden.squaredRadiusEvolution_at_one
attribute [local simp] Eden.squaredRadiusEvolution_at_two
attribute [local simp] Eden.squaredRadiusEvolution_at_zero
attribute [local simp] Eden.squaredRadiusEvolution_zero_time


attribute [local simp] Eden.planarDiagonal_apply

set_option autoImplicit true
noncomputable section
open Eden
namespace Eden
theorem _root_.solution (Ω : ℝ) {t : ℝ} (ht : 0 ≤ t) (p v : PlanarSpace) :
    fderiv ℝ (planarEvolution Ω t) p (planarRadialFrame p v) =
      planarAngularRotation Ω t (planarRadialFrame p (planarDiagonal (planarFactors t p) v)) := by
  have hsq := Real.sq_sqrt (add_nonneg (sq_nonneg (p 0)) (sq_nonneg (p 1)))
  have hx := planarDerivativeX_on_radialFrame Ω ht
    (radialCos (p 0) (p 1)) (radialSin (p 0) (p 1))
    (Real.sqrt (p 0 ^ 2 + p 1 ^ 2)) (v 0) (v 1) (radialCos_sq_add_radialSin_sq _ _)
  have hy := planarDerivativeY_on_radialFrame Ω ht
    (radialCos (p 0) (p 1)) (radialSin (p 0) (p 1))
    (Real.sqrt (p 0 ^ 2 + p 1 ^ 2)) (v 0) (v 1) (radialCos_sq_add_radialSin_sq _ _)
  simp only [radius_mul_radialCos, radius_mul_radialSin, hsq] at hx hy
  rw [fderiv_planarEvolution_apply Ω ht]
  ext i
  fin_cases i
  · simpa [planarRadialFrame, planarAngularRotation, rotatePlane, planarDiagonal,
      planarFactors, mul_comm] using hx
  · simpa [planarRadialFrame, planarAngularRotation, rotatePlane, planarDiagonal,
      planarFactors, mul_comm] using hy
end Eden
