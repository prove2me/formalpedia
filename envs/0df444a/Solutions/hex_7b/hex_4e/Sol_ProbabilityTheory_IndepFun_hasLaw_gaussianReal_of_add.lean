-- Prove2me | solution 1 for ProbabilityTheory.IndepFun.hasLaw_gaussianReal_of_add
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:40:43.606602+00:00
-- url     : https://prove2.me/submissions/c8760125-0ae2-4c4e-a78b-c2fe36fd8a07

import Definitions.hex_49.hex_b3.Def_BrownianMotion_Gaussian_CovMatrix_F000_BM8fd8dc52
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.CharacteristicFunction
import Theorems.hex_58.hex_b4.Thm_ProbabilityTheory_IndepFun_hasLaw_sub_of_gaussian


open MeasureTheory ProbabilityTheory Finset WithLp Complex
open scoped NNReal

open ProbabilityTheory

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

variable [Finite ι]

variable {X Y : Ω → ℝ} {μX μY : ℝ} {vX vY : ℝ≥0}
theorem solution
    (hX : HasLaw X (gaussianReal μX vX) P) (hY : HasLaw (X + Y) (gaussianReal μY vY) P)
    (h : IndepFun X Y P) :
    HasLaw Y (gaussianReal (μY - μX) (vY - vX)) P := by
  have h' := h
  rw [show Y = X + Y - X by simp] at h' ⊢
  apply h'.hasLaw_sub_of_gaussian hX hY
  rw [← @Real.toNNReal_coe vY, ← @variance_id_gaussianReal μY vY, ← hY.variance_eq,
    h.variance_add, hX.variance_eq, variance_id_gaussianReal, Real.toNNReal_add,
    Real.toNNReal_coe]
  any_goals simp
  · exact hX.hasGaussianLaw.memLp_two
  · convert hY.hasGaussianLaw.memLp_two.sub hX.hasGaussianLaw.memLp_two
    simp
