-- Prove2me | solution 1 for CVQKD.Discrete.unit_rotation
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:44:44.606488+00:00
-- url     : https://prove2.me/submissions/20112ea1-92d4-430c-9d0e-43d5275fc261

import Definitions.hex_36.hex_8a.Def_CVQKD_Discrete_Radial_Shift
import Definitions.hex_ac.hex_86.Def_CVQKD_Discrete_Radial_Units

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
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}

omit [CompleteSpace H] in
private theorem power_rotation (S : H →L[ℂ] H) (U : H ≃ₗᵢ[ℂ] H)
    (h : ∀ x, S (U x) = U (S x)) (a : ℕ) (x : H) :
    (S^a) (U x) = U ((S^a) x) := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ',radial_product,ih,h,radial_product]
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
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}

theorem solution (S : H →L[ℂ] H) (U : H ≃ₗᵢ[ℂ] H)
    (h : ∀ x, S (U x) = U (S x)) (a m : ℕ) (x : H) :
    matrixUnit S m a (U x) = U (matrixUnit S m a x) := by
  have he : S ∘L adjoint (U : H →L[ℂ] H) = adjoint (U : H →L[ℂ] H) ∘L S := by
    ext z : 1
    exact commute_equiv S U h z
  have hu := congrArg (adjoint : (H →L[ℂ] H) → _) he
  rw [adjoint_comp,adjoint_comp,adjoint_adjoint] at hu
  have hh : ∀ y, adjoint S (U y) = U (adjoint S y) := fun y => DFunLike.congr_fun hu.symm y
  simp only [matrixUnit,peel,startLevel,comp_apply,sub_apply,id_apply,
    power_rotation _ _ hh,hh,h,← map_sub U,power_rotation _ _ h]
