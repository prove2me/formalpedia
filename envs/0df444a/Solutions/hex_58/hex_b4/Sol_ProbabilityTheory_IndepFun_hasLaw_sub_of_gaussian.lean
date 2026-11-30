-- Prove2me | solution 1 for ProbabilityTheory.IndepFun.hasLaw_sub_of_gaussian
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:18:47.24204+00:00
-- url     : https://prove2.me/submissions/9b9ee1e3-697e-44df-a21c-387ac3a03490

import Theorems.hex_9e.hex_11.Thm_ProbabilityTheory_HasGaussianLaw_charFun_map_real
import Theorems.hex_15.hex_46.Thm_ProbabilityTheory_HasGaussianLaw_charFun_toLp_prodMk
import Theorems.hex_29.hex_87.Thm_ProbabilityTheory_IsGaussian_covarianceBilin_apply
import Theorems.hex_8f.hex_fc.Thm_ProbabilityTheory_covMatrix_apply_BM8fd8dc52
import Theorems.hex_01.hex_f4.Thm_ProbabilityTheory_covMatrix_map
import Theorems.hex_5b.hex_6f.Thm_ProbabilityTheory_covMatrix_mulVec
import Theorems.hex_2b.hex_07.Thm_ProbabilityTheory_covarianceBilin_apply_prod
import Theorems.hex_30.hex_0c.Thm_ProbabilityTheory_covarianceBilin_eq_dotProduct_covMatrix_mulVec
import Theorems.hex_32.hex_c0.Thm_ProbabilityTheory_dotProduct_covMatrix_mulVec
import Theorems.hex_af.hex_fe.Thm_ProbabilityTheory_isSymm_covarianceBilin
import Theorems.hex_9a.hex_ba.Thm_ProbabilityTheory_posSemidef_covMatrix
import Definitions.hex_49.hex_b3.Def_BrownianMotion_Gaussian_CovMatrix_F000_BM8fd8dc52
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.CharacteristicFunction



open MeasureTheory ProbabilityTheory Finset WithLp Complex
open scoped NNReal

open ProbabilityTheory

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

section charFun

variable [Fintype ι]

end charFun

variable [Finite ι]

variable {X Y : Ω → ℝ} {μX μY : ℝ} {vX vY : ℝ≥0}

theorem solution
    (hX : HasLaw X (gaussianReal μX vX) P) (hY : HasLaw Y (gaussianReal μY vY) P)
    (h1 : IndepFun X (Y - X) P) (h2 : vX ≤ vY) :
    HasLaw (Y - X) (gaussianReal (μY - μX) (vY - vX)) P := {
  map_eq := by
    have : IsProbabilityMeasure P := hX.hasGaussianLaw.isProbabilityMeasure
    refine Measure.ext_of_charFun <| funext fun t ↦ ?_
    apply mul_left_cancel₀ (a := charFun (P.map X) t)
    · rw [hX.map_eq, charFun_gaussianReal]
      exact Complex.exp_ne_zero _
    · rw [← Pi.mul_apply, ← h1.charFun_map_add_eq_mul, add_sub_cancel, hY.map_eq, hX.map_eq,
        charFun_gaussianReal, charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add,
        NNReal.coe_sub h2, Complex.ofReal_sub]
      · congr
        field_simp
        push_cast
        ring
      all_goals fun_prop
}
