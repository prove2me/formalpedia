-- Prove2me | solution 1 for RefractedLevy2010.Bridges.gaussianCharacteristicAmplitude
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:04:14.018069+00:00
-- url     : https://prove2.me/submissions/dd7865a4-b26f-4e50-aa50-4dbf9463a054

import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Theorems.hex_32.hex_53.Thm_ProbabilityTheory_integrable_levyCompensatedIntegrand

open MeasureTheory ProbabilityTheory Set Filter Complex
open scoped ENNReal Topology
noncomputable section

theorem solution (T : LevyKhintchineTriple) (t : ℝ) (ht : 0 < t) (ξ : ℝ) :
    ((t : ℂ)*Kyprianou.Ch01.levyTripleExponent T (ξ/t)).re ≤
      -((T.gaussianVariance : ℝ)*ξ^2/(2*t)) := by
  have hI := integrable_levyCompensatedIntegrand T.levyMeasure_isLevyMeasure (ξ/t)
  have hR : (∫ y, levyCompensatedIntegrand (ξ/t) y ∂T.levyMeasure).re =
      ∫ y, (levyCompensatedIntegrand (ξ/t) y).re ∂T.levyMeasure := (integral_re hI).symm
  have hNZ : (∫ y, (levyCompensatedIntegrand (ξ/t) y).re ∂T.levyMeasure) ≤ 0 := by
    apply integral_nonpos
    intro y
    change (levyCompensatedIntegrand (ξ/t) y).re ≤ 0
    unfold levyCompensatedIntegrand
    split_ifs <;> simpa [Complex.exp_re,Complex.mul_re,Complex.mul_im,sub_nonpos] using
      Real.cos_le_one (y*(ξ/t))
  unfold Kyprianou.Ch01.levyTripleExponent
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    Complex.add_re,Complex.sub_re,zero_mul,mul_zero,zero_add,add_zero,sub_zero,zero_sub]
  rw [hR]
  calc
    t * (-(↑T.gaussianVariance * (ξ / t) ^ 2 / 2) +
        ∫ y, (levyCompensatedIntegrand (ξ/t) y).re ∂T.levyMeasure) ≤
        t * -(↑T.gaussianVariance * (ξ / t) ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left (add_le_of_nonpos_right hNZ) ht.le
    _ = -((T.gaussianVariance : ℝ)*ξ^2/(2*t)) := by field_simp [ht.ne'] <;> ring
