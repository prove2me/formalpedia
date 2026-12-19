-- Prove2me | solution 1 for CVQKD.Discrete.joint_zero
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:13:06.029296+00:00
-- url     : https://prove2.me/submissions/f6f7543f-21e0-4988-970c-925bde510f5e

import Definitions.hex_91.hex_7b.Def_CVQKD_Discrete_Protocol_JointFilter

noncomputable section

/-! Regularised joint filter. A variational order proof in arbitrary
Hilbert spaces, without diagonalising either marginal. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
open scoped InnerProductSpace ComplexOrder ComplexConjugate
open ContinuousLinearMap InnerProductSpace
open CVQKD
open CVQKD.Discrete
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable [CompleteSpace H] [CompleteSpace G]
open scoped NNReal
open MeasureTheory Filter
open scoped Topology
open CVQKD.Heterodyne
open scoped ENNReal
variable {S : H →L[ℂ] H} (hS : S.IsPositive) (A : G →L[ℂ] H)

theorem solution (u : H) (hu : S u = 0) : jointAdjoint hS A u = 0 := by
  have h := joint_quarter_form hS A u
  rw [hu,inner_zero_left,Complex.zero_re] at h
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (jointAdjoint hS A u)])
