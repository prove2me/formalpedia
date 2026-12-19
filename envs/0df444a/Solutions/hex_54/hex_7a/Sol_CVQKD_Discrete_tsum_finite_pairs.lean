-- Prove2me | solution 1 for CVQKD.Discrete.tsum_finite_pairs
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:37:11.618476+00:00
-- url     : https://prove2.me/submissions/519bc321-a196-4028-8bc4-4b5fe0babe1f

import Definitions.hex_e3.hex_35.Def_CVQKD_Discrete_Covariance_Precision

noncomputable section

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} {n m l : ℕ}

private theorem tsum_finite_product (n : ℕ) (f : Fin n → I → ℝ≥0∞) :
    ∑' k : Fin n → I, (∏ i, f i (k i)) = ∏ i, ∑' a, f i a := by
  induction n with
  | zero =>
    let : Unique (Fin 0 → I) := ⟨⟨fun i => Fin.elim0 i⟩,fun _ => funext fun i => Fin.elim0 i⟩
    let : Fintype (Fin 0 → I) := Fintype.ofSubsingleton default
    rw [tsum_fintype, Fintype.sum_unique]
    simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => I)).tsum_eq,ENNReal.tsum_prod']
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      ENNReal.tsum_mul_left, ih, ENNReal.tsum_mul_right]
end CVQKD.Discrete
end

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
  [MeasurableSpace X] {μ : Measure X} {n m l : ℕ}

theorem solution (n : ℕ) (f : Fin n → I → J → ℝ≥0∞) :
    (∑' k : Fin n → I, ∑' j : Fin n → J, ∏ i, f i (k i) (j i)) =
      ∏ i, ∑' a, ∑' b, f i a b := by
  simp_rw [tsum_finite_product]
  exact tsum_finite_product n (fun i a => ∑' b, f i a b)
