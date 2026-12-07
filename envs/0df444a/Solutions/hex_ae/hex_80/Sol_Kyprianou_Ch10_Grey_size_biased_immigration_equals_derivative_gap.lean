-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.size_biased_immigration_equals_derivative_gap
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:51:09.836014+00:00
-- url     : https://prove2.me/submissions/a2ca41b3-43bf-4d91-9bb5-c99e91f02a63

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Theorems.hex_a6.hex_b2.Thm_Kyprianou_Ch10_Grey_finite_slope_iff_large_jump_first_moment
import Theorems.hex_cd.hex_56.Thm_Kyprianou_Ch10_Grey_finite_slope_value
import Theorems.hex_9d.hex_84.Thm_Kyprianou_Ch10_Grey_branching_derivative_at_positive_parameter

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (sizeBiasedImmigration)

theorem solution (T : Mechanism.Parameters) (ρ : ℝ)
    (hρ : HasRightSlope (Mechanism.psi T) (ρ : EReal)) (θ : Time) (hθ : 0 < θ) :
    sizeBiasedImmigration T θ = ENNReal.ofReal
      (deriv (fun r : ℝ => Mechanism.psi T (Real.toNNReal r)) (θ : ℝ) - ρ) := by
  have hM := (Kyprianou.Ch10.Grey.finite_slope_iff_large_jump_first_moment T).mp ⟨ρ,hρ⟩
  have hs := Kyprianou.Ch10.Grey.finite_slope_value T hM ρ hρ
  obtain ⟨hDi,hDer⟩ := Kyprianou.Ch10.Grey.branching_derivative_at_positive_parameter T hM θ hθ
  let e := fun z : Time => Real.exp (-(θ : ℝ) * (z : ℝ))
  let D := fun z : Time => if z < 1 then (z : ℝ) * (1-e z) else -(z : ℝ) * e z
  let G := fun z : Time => (z : ℝ) * (1-e z)
  let B := (Ici (1 : Time)).indicator (fun z : Time => (z : ℝ))
  change Integrable D T.jumps at hDi
  have hBi : Integrable B T.jumps := by
    change Integrable ((Ici (1 : Time)).indicator (fun z : Time => (z : ℝ))) T.jumps
    rw [integrable_indicator_iff measurableSet_Ici]
    apply (lintegral_ofReal_ne_top_iff_integrable NNReal.continuous_coe.measurable.aestronglyMeasurable
      (Eventually.of_forall fun z : Time => z.coe_nonneg)).mp
    simpa using hM.ne
  have hGz (z : Time) : G z = D z + B z := by
    by_cases hz : z < 1
    · have he : z ∉ Ici (1 : Time) := hz.not_ge
      simp [G,D,B,hz,he]
    · have he : z ∈ Ici (1 : Time) := le_of_not_gt hz
      simp [G,D,B,hz,he]
      ring
  have hGi : Integrable G T.jumps :=
    (hDi.add hBi).congr (Eventually.of_forall fun z => (hGz z).symm)
  have hGn (z : Time) : 0 ≤ G z := by
    apply mul_nonneg z.coe_nonneg
    apply sub_nonneg.mpr
    change Real.exp (-(θ : ℝ) * (z : ℝ)) ≤ 1
    exact Real.exp_le_one_iff.mpr (by
      rw [neg_mul]
      exact neg_nonpos.mpr (mul_nonneg θ.coe_nonneg z.coe_nonneg))
  have hInt : (∫ z, G z ∂T.jumps) = (∫ z, D z ∂T.jumps) + ∫ z in Ici (1 : Time), (z : ℝ) ∂T.jumps := by
    simp_rw [hGz]
    rw [integral_add hDi hBi]
    rw [show B = _ from rfl,integral_indicator measurableSet_Ici]
  have hform : deriv (fun r : ℝ => Mechanism.psi T (Real.toNNReal r)) (θ : ℝ) - ρ =
      (T.gaussianVariance : ℝ) * (θ : ℝ) + ∫ z, G z ∂T.jumps := by
    rw [hDer.deriv,hs,hInt]
    change (-T.drift + ↑T.gaussianVariance * (θ : ℝ) + (∫ z, D z ∂T.jumps)) -
      (-T.drift - (∫ z in Ici (1 : Time), (z : ℝ) ∂T.jumps)) = _
    ring
  rw [hform,ENNReal.ofReal_add (mul_nonneg T.gaussianVariance.coe_nonneg θ.coe_nonneg)
    (integral_nonneg hGn),ENNReal.ofReal_mul T.gaussianVariance.coe_nonneg,
    ENNReal.ofReal_coe_nnreal,ENNReal.ofReal_coe_nnreal,
    ofReal_integral_eq_lintegral_ofReal hGi (Eventually.of_forall hGn)]
  unfold sizeBiasedImmigration
  congr 1
  apply lintegral_congr
  intro z
  rw [show ENNReal.ofReal (G z) = (z : Mass) * Immigration.kernel θ z by
    rw [show G z = (z : ℝ) * (1 - e z) from rfl,
      ENNReal.ofReal_mul z.coe_nonneg,ENNReal.ofReal_coe_nnreal]
    simp only [Immigration.kernel,e,neg_mul]]
  exact mul_comm _ _
