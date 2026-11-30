-- Prove2me | solution 1 for OAI.SharpPlanar.kernelMoment_segment_bound_e
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-06T20:21:27.476698+00:00
-- url     : https://prove2.me/submissions/f0bae35c-7a56-412b-b99c-afb0c013a81c

import Mathlib
import Definitions.hex_73.hex_23.Def_OAIQ098E125
import Theorems.hex_fc.hex_23.Thm_OAI_SharpPlanar_lambdaCap_nonneg_e
import Theorems.hex_ab.hex_80.Thm_OAI_SharpPlanar_piece_kernel_bounds_e
import Theorems.hex_e8.hex_ef.Thm_OAI_SharpPlanar_zCap_nonneg_e

section
-- module Solutions.OAIQ098_PP.PlanarPacking_CanonicalRows
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

open scoped BigOperators ComplexConjugate ENNReal
open MeasureTheory

namespace SharpPlanar
open IntegerBasis

lemma kernelMoment_segment_bound_e_oai (j : Fin 6) (ell : ℕ) {s t : ℝ} (hs : 0 ≤ s)
    (ht : (j.val:ℝ)/6 ≤ t ∧ t ≤ ((j.val:ℝ)+1)/6) :
    ‖kernelMoment ell s t‖ ≤ segmentEnvelope j ell s t := by
  obtain ⟨hl,hz,hi⟩ := piece_kernel_bounds_e j ht
  have hex : ‖Complex.exp (Complex.I*Real.pi*z t*s)‖ ≤
      Real.exp (-Real.pi*dampingCap ⟨j.val+1,by omega⟩*s)*
      Real.exp (-(Real.pi*slopeCap j*s)*(((j.val:ℝ)+1)/6-t)) := by
    rw [← Real.exp_add,Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,one_mul,zero_sub,
      sub_zero,zero_add]
    nlinarith [mul_le_mul_of_nonneg_right hi (mul_nonneg Real.pi_pos.le hs)]
  unfold kernelMoment segmentEnvelope
  rw [norm_mul,norm_mul,norm_pow,norm_mul,norm_mul,Complex.norm_I,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,one_mul]
  have hp : (Real.pi*‖z t‖)^ell ≤ (Real.pi*zCap ⟨j.val,by omega⟩)^ell := by
    gcongr
  calc
    _ ≤ lambdaCap ⟨j.val,by omega⟩*(Real.pi*zCap ⟨j.val,by omega⟩)^ell *
        (Real.exp (-Real.pi*dampingCap ⟨j.val+1,by omega⟩*s)*
         Real.exp (-(Real.pi*slopeCap j*s)*(((j.val:ℝ)+1)/6-t))) :=
      mul_le_mul (mul_le_mul hl hp (by positivity) (lambdaCap_nonneg_e _)) hex
        (norm_nonneg _) (mul_nonneg (lambdaCap_nonneg_e _) (pow_nonneg (mul_nonneg Real.pi_pos.le (zCap_nonneg_e _)) _))
    _ = _ := by ring

end SharpPlanar

end OAI
end

theorem solution : type_of% @OAI.SharpPlanar.kernelMoment_segment_bound_e_oai := @OAI.SharpPlanar.kernelMoment_segment_bound_e_oai
