-- Prove2me | solution 1 for CVQKD.Discrete.joint_domination
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:13:13.257484+00:00
-- url     : https://prove2.me/submissions/42383588-ba24-4f11-89b5-dc9fc9989431

import Definitions.hex_91.hex_7b.Def_CVQKD_Discrete_Protocol_JointFilter
import Definitions.hex_a4.hex_98.Def_CVQKD_Discrete_Protocol_Regularized
import Definitions.hex_6c.hex_3c.Def_CVQKD_Discrete_Protocol_Stability
import Theorems.hex_c6.hex_7c.Thm_CVQKD_Discrete_regularized_domination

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
variable {S : H →L[ℂ] H} (hS : S.IsPositive) (A : G →L[ℂ] H)

theorem solution :
    (jointAmplitude hS A).comp (adjoint (jointAmplitude hS A)) ≤ (1/4:ℝ) • S := by
  unfold jointAmplitude
  rw [adjoint_adjoint]
  have hc : Continuous (fun V : H →L[ℂ] G => (adjoint V).comp V) :=
    adjoint.continuous.clm_comp continuous_id
  exact le_of_tendsto ((hc.tendsto _).comp (joint_limit hS A))
    (Eventually.of_forall fun k => regularized_domination hS A (regScale_pos k))
