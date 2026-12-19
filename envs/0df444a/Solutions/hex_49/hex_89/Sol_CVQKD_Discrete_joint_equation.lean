-- Prove2me | solution 1 for CVQKD.Discrete.joint_equation
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:13:09.758797+00:00
-- url     : https://prove2.me/submissions/65043a63-2629-4feb-b56d-009d273e6573

import Definitions.hex_91.hex_7b.Def_CVQKD_Discrete_Protocol_JointFilter
import Definitions.hex_a4.hex_98.Def_CVQKD_Discrete_Protocol_Regularized
import Definitions.hex_6c.hex_3c.Def_CVQKD_Discrete_Protocol_Stability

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

theorem solution (x : H) :
    jointAdjoint hS A (S x) = adjoint A (S x - A (jointAdjoint hS A x)) := by
  have ht := joint_apply_limit hS A x
  have hl := ((adjoint A).continuous.tendsto _).comp
    ((tendsto_const_nhds (x := S x)).sub ((A.continuous.tendsto _).comp ht))
  have hz := (Complex.continuous_ofReal.continuousAt.tendsto.comp regScale_zero).smul ht
  rw [Complex.ofReal_zero,zero_smul] at hz
  have he := hl.sub hz
  rw [sub_zero] at he
  apply tendsto_nhds_unique (joint_apply_limit hS A (S x))
  exact he.congr' (Eventually.of_forall fun k =>
    (regularized_equation hS A (regScale_pos k) x).symm)
