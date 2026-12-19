-- Prove2me | solution 1 for CVQKD.Discrete.ScoreTest.charge_accepted
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:39:45.93705+00:00
-- url     : https://prove2.me/submissions/674e0fee-91bc-47a3-aa9d-41dd8ec753e2

import Definitions.hex_5f.hex_ac.Def_CVQKD_Discrete_OpticalScore
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_6c.hex_34.Def_CVQKD_Discrete_Recovery_RecordKets
import Definitions.hex_2f.hex_19.Def_CVQKD_Discrete_Recovery_Spectator
import Definitions.hex_80.hex_71.Def_CVQKD_Discrete_Recovery_TensorScore
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section

/-! Charges and acceptance are evaluated on the original samples. The
additional measurable test can include, for example, energy constraints. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
variable {n m l : ℕ}
open CVQKD.Discrete.ScoreTest
variable (T : ScoreTest n m l)

theorem solution {s : ℝ} (hs : 0 ≤ s) (y : Outcome n)
    (w : (Fin n → Fin m) → Outcome n → ℝ≥0∞) :
    ∑ r, (T.accepted r).indicator (w r) y ≤ ENNReal.ofReal (Real.exp (s * (n * T.τ))) *
      ∑ r, samplePrice s T.h T.a T.q (WithLp.ofLp y) r * w r y := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r _
  by_cases hr : y ∈ T.accepted r
  · rw [Set.indicator_of_mem hr, ← mul_assoc]
    apply le_mul_of_one_le_left'
    unfold samplePrice scoreWeight
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le),
      ← Real.exp_sum, ← Finset.mul_sum, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add]
    apply ENNReal.one_le_ofReal.mpr
    apply Real.one_le_exp_iff.mpr
    rw [neg_mul, ← sub_eq_add_neg]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hr.2.1 hs)
  · rw [Set.indicator_of_notMem hr]
    exact bot_le
