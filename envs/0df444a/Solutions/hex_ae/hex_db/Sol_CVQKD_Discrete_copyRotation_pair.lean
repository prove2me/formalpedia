-- Prove2me | solution 1 for CVQKD.Discrete.copyRotation_pair
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:42:21.425795+00:00
-- url     : https://prove2.me/submissions/c0fa8cbb-036e-489c-862e-e927e54ee0ef

import Definitions.hex_02.hex_f6.Def_CVQKD_Discrete_Radial_Pair
import Definitions.hex_24.hex_5f.Def_CVQKD_Discrete_Radial_Polar
import Definitions.hex_76.hex_de.Def_CVQKD_Fock_Gram
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_ff.hex_92.Def_CVQKD_Invariant_ModeRegrouping
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
open MvPolynomial

theorem solution (n : ℕ) (U : ModeUnitary n) :
    linearSubstitution (copyRotation n U) (radialPair n) = radialPair n := by
  have h (s t : Fin n) : ∑ r, conj (U s r) * U t r = if s = t then 1 else 0 := by
    have hU := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A t s) U.property.2
    simpa only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply, starRingEnd_apply,mul_comm,eq_comm] using hU
  have h0 (r : Fin n) :
      linearSubstitution (copyRotation n U) (MvPolynomial.X (r,0)) =
      ∑ s, conj (U s r) • MvPolynomial.X (s,(0:Fin 2)) := by
    simp [linearSubstitution_X,copyRotation,abUnitary,abMatrix,Fintype.sum_prod_type,Fin.sum_univ_two]
  have h1 (r : Fin n) :
      linearSubstitution (copyRotation n U) (MvPolynomial.X (r,1)) =
      ∑ s, U s r • MvPolynomial.X (s,(1:Fin 2)) := by
    simp [linearSubstitution_X,copyRotation,abUnitary,abMatrix,Fintype.sum_prod_type,Fin.sum_univ_two]
  simp only [radialPair,map_sum,map_mul,h0,h1,Finset.sum_mul,Finset.mul_sum,smul_mul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm]
  simp [← Finset.sum_smul,h,ite_smul,eq_comm]
