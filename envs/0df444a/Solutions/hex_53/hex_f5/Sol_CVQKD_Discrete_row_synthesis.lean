-- Prove2me | solution 1 for CVQKD.Discrete.row_synthesis
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:46:50.589937+00:00
-- url     : https://prove2.me/submissions/c2152080-acb4-4265-96f2-c789e607b043

import Definitions.hex_ac.hex_86.Def_CVQKD_Discrete_Radial_Units
import Definitions.hex_6e.hex_ce.Def_CVQKD_Discrete_Synthesis_Family
import Theorems.hex_4a.hex_b0.Thm_CVQKD_Discrete_peel_total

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
variable {K q : ℕ}

theorem solution (S : H →L[ℂ] H)
    (hs : adjoint S ∘L S = ContinuousLinearMap.id ℂ H) (x : Fin K × Fin q → H) :
    ‖∑ i, matrixUnit S i.1 i.2 (x i)‖^2 ≤ q * ∑ i, ‖x i‖^2 := by
  let y := ∑ i, matrixUnit S i.1 i.2 (x i)
  by_cases hy : y = 0
  · change ‖y‖^2 ≤ _
    rw [hy,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    positivity
  have hp : ∑ i : Fin K × Fin q, ‖peel S i.1 y‖^2 ≤ q * ‖y‖^2 := by
    rw [Fintype.sum_prod_type_right]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,peel_total S hs]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (Nat.cast_nonneg _)
  have he (a : Fin q) (z : H) : ‖peel S a z‖^2 ≤ ‖z‖^2 := by
    apply (Finset.single_le_sum (f := fun b : Fin q => ‖peel S b z‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ a)).trans
    rw [peel_total S hs]
    exact sub_le_self _ (sq_nonneg _)
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (f := fun i : Fin K × Fin q => ‖peel S i.1 y‖^2) (g := fun i => ‖x i‖^2)
    (r := fun i => ‖inner ℂ y (matrixUnit S i.1 i.2 (x i))‖)
    (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _) (fun i _ => by
      rw [matrixUnit_inner S hs]
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (he i.2 _) (sq_nonneg _))
  have hh : ‖inner ℂ y y‖^2 ≤ (q * ‖y‖^2) * ∑ i, ‖x i‖^2 := by
    have hz : inner ℂ y y = ∑ i, inner ℂ y (matrixUnit S i.1 i.2 (x i)) :=
      inner_sum _ _ _
    rw [hz]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
      (hc.trans (mul_le_mul_of_nonneg_right hp (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg y)] at hh
  change ‖y‖^2 ≤ _
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (norm_pos_iff.mpr hy))
  nlinarith only [hh]
