-- Prove2me | solution 1 for CVQKD.Energy.ballEffect_quadratic
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:40.108771+00:00
-- url     : https://prove2.me/submissions/710a2c67-9db0-41d0-aee7-007129caa07b

import Definitions.hex_ea.hex_cf.Def_CVQKD_Energy_Definitions
import Definitions.hex_09.hex_72.Def_CVQKD_Energy_Definitions_GaussExt
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_4b.hex_d4.Def_CVQKD_Heterodyne_Resolution
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Definitions.hex_68.hex_e4.Def_CVQKD_Purification_SeparableTensor
import Theorems.hex_b0.hex_44.Thm_CVQKD_Operator_diagonal_rankOne_integral

noncomputable section

section
/-! The actual bounded-ball integral of ordinary optical coherent projectors.
Global POVM normalization is reused only in its proved weak form. -/

set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder ComplexConjugate
open MeasureTheory Set
namespace CVQKD.Energy
open CVQKD.Fock CVQKD.Heterodyne CVQKD.Operator
variable {M : Type*} [Fintype M] [DecidableEq M]

omit [DecidableEq M] in
private theorem amplitudeBall_eq_closedBall {R : ℝ} (hR : 0 ≤ R) :
    amplitudeBall M R = Metric.closedBall 0 (Real.sqrt R) := by
  ext α
  simp only [amplitudeBall, mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
  constructor <;> intro h <;>
    nlinarith [Real.sq_sqrt hR, Real.sqrt_nonneg R, norm_nonneg α]

omit [DecidableEq M] in
private theorem amplitudeBall_measure_ne_top {R : ℝ} (hR : 0 ≤ R) :
    opticalMeasure M (amplitudeBall M R) ≠ ⊤ := by
  rw [opticalMeasure, Measure.smul_apply, smul_eq_mul, amplitudeBall_eq_closedBall hR]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne

private theorem integrableOn_opticalRankOne_ball {R : ℝ} (hR : 0 ≤ R) :
    IntegrableOn (fun α : Amplitudes M =>
      InnerProductSpace.rankOne ℂ (opticalCoherent α) (opticalCoherent α))
      (amplitudeBall M R) (opticalMeasure M) := by
  let : IsFiniteMeasure ((opticalMeasure M).restrict (amplitudeBall M R)) :=
    isFiniteMeasure_restrict.mpr (amplitudeBall_measure_ne_top hR)
  exact integrable_rankOne_of_norm_one continuous_opticalCoherent.aestronglyMeasurable
    (Filter.Eventually.of_forall opticalCoherent_norm)
end CVQKD.Energy
end

/-! The actual bounded-ball integral of ordinary optical coherent projectors.
Global POVM normalization is reused only in its proved weak form. -/
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder ComplexConjugate
open MeasureTheory Set
open CVQKD
open CVQKD.Energy
open CVQKD.Fock CVQKD.Heterodyne CVQKD.Operator
variable {M : Type*} [Fintype M] [DecidableEq M]

theorem solution {R : ℝ} (hR : 0 ≤ R) (v : Space M) :
    (inner ℂ v (ballEffect M R v)).re =
      ∫ α in amplitudeBall M R, ‖opticalAmplitude v α‖ ^ 2 ∂opticalMeasure M := by
  rw [ballEffect, diagonal_rankOne_integral (integrableOn_opticalRankOne_ball hR)]
  apply integral_congr_ae
  filter_upwards with α
  congr 1
  exact norm_inner_symm v (opticalCoherent α)
