-- Prove2me | solution 1 for CVQKD.Discrete.shrink_cost
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:27:06.943353+00:00
-- url     : https://prove2.me/submissions/263c15f4-fbf5-407a-8dd7-06c6f7767c27

import Definitions.hex_95.hex_94.Def_CVQKD_Discrete_Assembly_Coefficient
import Definitions.hex_d1.hex_a9.Def_CVQKD_Discrete_Assembly_Combined
import Definitions.hex_38.hex_af.Def_CVQKD_Discrete_Assembly_Pointwise
import Definitions.hex_44.hex_7a.Def_CVQKD_Discrete_Projection_Shrink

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

theorem solution {x y d : ℝ} (hd : 0 ≤ d) :
    let a := shrink x
    let b := shrink y
    a*b*d + a*(a-b)*x + b*(b-a)*y ≤ d := by
  have hh (u v : ℝ) (hu : u ≤ v) :
      (shrink u - shrink v)*(shrink u*u - shrink v*v) ≤ 0 := by
    have h : shrink v ≤ shrink u := inv_anti₀ (by positivity : 0 < max 1 u) (max_le_max le_rfl hu)
    rw [shrink_mul,shrink_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) (sub_nonpos.mpr (min_le_min le_rfl hu))
  have h : (shrink x - shrink y)*(shrink x*x - shrink y*y) ≤ 0 := by
    rcases le_total x y with h|h
    · exact hh _ _ h
    · rw [← neg_sub (shrink y) (shrink x),← neg_sub (shrink y*y) (shrink x*x),neg_mul_neg]
      exact hh _ _ h
  have ha := mul_le_one₀ (shrink_range x).2 (shrink_range y).1.le (shrink_range y).2
  dsimp only
  linarith [mul_le_of_le_one_left hd ha]
