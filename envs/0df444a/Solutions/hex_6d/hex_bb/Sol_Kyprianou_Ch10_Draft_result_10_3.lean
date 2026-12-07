-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.result_10_3
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T10:33:02.593955+00:00
-- url     : https://prove2.me/submissions/9ea2d1b3-fadd-4424-9556-f708c084fd5c

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Theorems.hex_72.hex_be.Thm_Kyprianou_Ch10_Grey_conservative_iff_grey_near_zero
import Theorems.hex_45.hex_a7.Thm_Kyprianou_Ch10_Grey_conservative_no_killing
import Theorems.hex_12.hex_fd.Thm_Kyprianou_Ch10_Grey_conservative_of_finite_right_slope
import Theorems.hex_a6.hex_b2.Thm_Kyprianou_Ch10_Grey_finite_slope_iff_large_jump_first_moment

set_option autoImplicit false
open MeasureTheory
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem solution : StageD1Certificates.certTheorem10_3 := by
  intro Ω m
  letI : MeasurableSpace Ω := m
  intro Y T _ _ _ hT
  have hmoment := Grey.finite_slope_iff_large_jump_first_moment T
  have hfinite : (T.killing = 0 ∧
      ∃ r : ℝ, HasRightSlope (Mechanism.psi T) (r : EReal)) →
      ConservativePopulation Y := by
    rintro ⟨hkill,r,hr⟩
    exact Grey.conservative_of_finite_right_slope Y T hT hkill r hr
  exact ⟨Grey.conservative_iff_grey_near_zero Y T hT,
    Grey.conservative_no_killing Y T hT,
    hfinite,
    fun h => hfinite ⟨h.1,hmoment.mpr h.2⟩,
    hmoment⟩
