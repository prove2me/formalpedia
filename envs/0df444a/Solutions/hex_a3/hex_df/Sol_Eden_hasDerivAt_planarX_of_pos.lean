-- Prove2me | solution 1 for Eden.hasDerivAt_planarX_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T13:12:49.388538+00:00
-- url     : https://prove2.me/submissions/3a942a5c-01c9-4182-a079-48abb707656e

import Definitions.hex_d2.hex_59.Def_Eden_ScalarCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Definitions.hex_d9.hex_5a.Def_Eden_PlanarFlow
import Theorems.hex_30.hex_89.Thm_Eden_planarX_zero_time
import Theorems.hex_b6.hex_92.Thm_Eden_planarY_zero_time
import Theorems.hex_43.hex_fa.Thm_Eden_planarX_origin
import Theorems.hex_67.hex_15.Thm_Eden_planarY_origin
import Theorems.hex_a9.hex_d2.Thm_Eden_planar_radius_sq_of_pos
import Theorems.hex_43.hex_df.Thm_Eden_amplitudeSq_at_zero
import Theorems.hex_38.hex_66.Thm_Eden_amplitudeSq_zero_time
import Theorems.hex_b1.hex_cd.Thm_Eden_hasDerivAt_planarAmplitude_of_pos
import Theorems.hex_35.hex_2d.Thm_Eden_planarAmplitude_zero_time
import Theorems.hex_16.hex_48.Thm_Eden_radialDiscriminant_at_two
import Theorems.hex_d7.hex_12.Thm_Eden_radialDiscriminant_at_zero
import Theorems.hex_2c.hex_e1.Thm_Eden_radialDiscriminant_zero_time
import Theorems.hex_4f.hex_a4.Thm_Eden_squaredRadiusEvolution_at_one
import Theorems.hex_3f.hex_44.Thm_Eden_squaredRadiusEvolution_at_two
import Theorems.hex_0a.hex_3b.Thm_Eden_squaredRadiusEvolution_at_zero
import Theorems.hex_d0.hex_b4.Thm_Eden_squaredRadiusEvolution_zero_time
attribute [local simp] Eden.amplitudeSq_at_zero
attribute [local simp] Eden.amplitudeSq_zero_time
attribute [local simp] Eden.planarAmplitude_zero_time
attribute [local simp] Eden.radialDiscriminant_at_two
attribute [local simp] Eden.radialDiscriminant_at_zero
attribute [local simp] Eden.radialDiscriminant_zero_time
attribute [local simp] Eden.squaredRadiusEvolution_at_one
attribute [local simp] Eden.squaredRadiusEvolution_at_two
attribute [local simp] Eden.squaredRadiusEvolution_at_zero
attribute [local simp] Eden.squaredRadiusEvolution_zero_time


attribute [local simp] Eden.planarX_zero_time
attribute [local simp] Eden.planarY_zero_time
attribute [local simp] Eden.planarX_origin
attribute [local simp] Eden.planarY_origin

set_option autoImplicit true
noncomputable section
open Eden
namespace Eden
theorem _root_.solution (Ω : ℝ) {t x y : ℝ}
    (hD : 0 < radialDiscriminant t (x ^ 2 + y ^ 2))
    (hB : 0 < amplitudeSq t (x ^ 2 + y ^ 2)) :
    HasDerivAt (fun τ => planarX Ω τ x y)
      (q (planarX Ω t x y ^ 2 + planarY Ω t x y ^ 2) * planarX Ω t x y -
        Ω * planarY Ω t x y) t := by
  have hc := ((hasDerivAt_id t).const_mul Ω).cos
  have hsn := ((hasDerivAt_id t).const_mul Ω).sin
  have hrot := (hc.const_mul x).sub (hsn.const_mul y)
  apply ((hasDerivAt_planarAmplitude_of_pos hD hB).mul hrot).congr_deriv
  rw [planar_radius_sq_of_pos Ω hD hB]
  dsimp [planarX, planarY]
  ring
end Eden
