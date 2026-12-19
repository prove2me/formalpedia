-- Prove2me | solution 1 for CVQKD.Discrete.slope_cross
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:40:03.102322+00:00
-- url     : https://prove2.me/submissions/deea673a-91f4-4e15-a109-bc5057c7c1e2

import Definitions.hex_69.hex_15.Def_CVQKD_Discrete_Correction_Compare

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

private theorem scale_sinh {a b L : ℝ} (ha : 0 < a) (hab : a ≤ b) (hL : 0 ≤ L) :
    b * Real.sinh (a*L) ≤ a * Real.sinh (b*L) := by
  let f := fun t => a * Real.sinh (b*t) - b * Real.sinh (a*t)
  have hd (t : ℝ) : HasDerivAt f (a*b*(Real.cosh (b*t)-Real.cosh (a*t))) t := by
    convert! (((hasDerivAt_id' t).const_mul b).sinh.const_mul a).sub
      (((hasDerivAt_id' t).const_mul a).sinh.const_mul b) using 1
    ring
  have hm : MonotoneOn f (Set.Icc 0 L) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t _ => (hd t).continuousAt.continuousWithinAt
    · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
    intro t ht
    have ht' : 0 ≤ t := (interior_subset ht).1
    have hb := ha.trans_le hab
    rw [(hd t).deriv]
    refine mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cosh_le_cosh.mpr ?_))
    rw [abs_of_nonneg (by positivity : 0 ≤ a*t),abs_of_nonneg (by positivity : 0 ≤ b*t)]
    exact mul_le_mul_of_nonneg_right hab ht'
  have hg := hm ⟨le_rfl,hL⟩ ⟨hL,le_rfl⟩ hL
  simpa [f,sub_nonneg] using hg

private theorem sq_sinh_rpow {t : ℝ} (ht : 0 < t) (s : ℝ) :
    (1-t^s)^2 = t^s * (2*Real.sinh (s*(-Real.log t / 2)))^2 := by
  let z := s*(-Real.log t/2)
  have he : t^s = Real.exp (-z)^2 := by
    rw [Real.rpow_def_of_pos ht,sq,← Real.exp_add]
    congr 1
    unfold z
    ring
  change _ = _ * (2 * Real.sinh z)^2
  rw [he, ← mul_pow,Real.sinh_eq]
  have hi : Real.exp (-z) * Real.exp z = 1 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  congr 1
  linear_combination -hi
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

theorem solution {a b t : ℝ} (ha : 0 < a) (hab : a ≤ b) (ht : 0 < t) (ht' : t < 1) :
    b*t^b * (1-t^a)^2 ≤ a*t^a * (1-t^b)^2 := by
  let L := -Real.log t/2
  have hL : 0 ≤ L := by
    unfold L
    exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos ht.le ht'.le)) (by norm_num)
  have hm := scale_sinh ha hab hL
  have hu : 0 ≤ Real.sinh (a*L) := Real.sinh_nonneg_iff.mpr (by positivity)
  have hv : 0 ≤ Real.sinh (b*L) :=
    Real.sinh_nonneg_iff.mpr (mul_nonneg (ha.le.trans hab) hL)
  have hs : Real.sinh (a*L) ≤ Real.sinh (b*L) :=
    Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_right hab hL)
  have hd := mul_le_mul hm hs hu (mul_nonneg ha.le hv)
  rw [sq_sinh_rpow ht a,sq_sinh_rpow ht b]
  dsimp [L] at hd
  linear_combination (4*t^a*t^b)*hd
