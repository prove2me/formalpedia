-- Prove2me | solution 1 for CVQKD.Discrete.radialMatrix_bound
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:47:26.932176+00:00
-- url     : https://prove2.me/submissions/8d257287-da2e-4599-b927-f41494744792

import Definitions.hex_d0.hex_07.Def_CVQKD_Discrete_Radial_Matrix
import Definitions.hex_ac.hex_86.Def_CVQKD_Discrete_Radial_Units
import Theorems.hex_9b.hex_d9.Thm_CVQKD_Discrete_matrix_element_bound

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

variable (S : H →L[ℂ] H) (hs : adjoint S ∘L S = ContinuousLinearMap.id ℂ H)
  {K q : ℕ} (g : Fin K × Fin q → ℂ)

include hs

private theorem radialMatrix_element (x y : H) :
    ‖inner ℂ y (radialMatrix S g x)‖^2 ≤
      (radialSize g)^2 * (‖y‖^2 * ‖x‖^2) := by
  let f (i : Fin K × Fin q) := g i * inner ℂ y (matrixUnit S i.1 i.2 x)
  have he : inner ℂ y (radialMatrix S g x) = ∑ i, f i := by
    simp only [radialMatrix,sum_apply,inner_sum,smul_apply,inner_smul_right,f]
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (f := fun i => ‖g i‖^2) (g := fun i => ‖inner ℂ y (matrixUnit S i.1 i.2 x)‖^2)
    (r := fun i => ‖f i‖) (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _)
    (fun i _ => by unfold f; rw [norm_mul,mul_pow])
  rw [he, radialSize_sq]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (hc.trans (mul_le_mul_of_nonneg_left (matrix_element_bound S hs K q x y)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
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
variable (S : H →L[ℂ] H) (hs : adjoint S ∘L S = ContinuousLinearMap.id ℂ H)
  {K q : ℕ} (g : Fin K × Fin q → ℂ)
include hs

theorem solution : ‖radialMatrix S g‖ ≤ radialSize g := by
  have hp : 0 ≤ radialSize g := Real.sqrt_nonneg _
  refine opNorm_le_bound _ hp (fun x => ?_)
  let y := radialMatrix S g x
  have hh := radialMatrix_element S hs g x y
  change ‖inner ℂ y y‖^2 ≤ _ at hh
  rw [inner_self_eq_norm_sq_to_K,norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg y)] at hh
  change ‖y‖ ≤ radialSize g * ‖x‖
  by_cases hy : y = 0
  · rw [hy,norm_zero]; positivity
  have hn := norm_pos_iff.mpr hy
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn)
  rw [mul_pow]
  nlinarith only [hh]
