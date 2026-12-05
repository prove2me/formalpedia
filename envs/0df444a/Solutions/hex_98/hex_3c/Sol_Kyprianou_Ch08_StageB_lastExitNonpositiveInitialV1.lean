-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.lastExitNonpositiveInitialV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:24:57.177636+00:00
-- url     : https://prove2.me/submissions/051c08d4-fd0b-487e-9ade-a9525281b3d6

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (ψ W₀ Wq : ℝ → ℝ) (d q y : ℝ)
    (hq : 0 < q) (hy : y ≤ 0) (hW₀ : IsQScale ψ 0 W₀) (hWq : IsQScale ψ q Wq)
    (hφp : 0 ≤ Phi ψ q) (hφ : Phi ψ 0 < Phi ψ q)
    (hψφ : ψ (Phi ψ q) = q) :
    q * (∫ x in Ici (0 : ℝ), unrestrictedPotentialDensity ψ q Wq (x-y) * (d * W₀ x)) =
      d * deriv (Phi ψ) q * Real.exp (Phi ψ q * y) := by
  let C := d * deriv (Phi ψ) q * Real.exp (Phi ψ q * y)
  let e := fun x : ℝ => Real.exp (-Phi ψ q*x)*W₀ x
  have hE : (∫ x in Ioi (0 : ℝ), e x) = q⁻¹ := by
    have h := (hW₀.2.2.2.2.2 (Phi ψ q) hφp hφ).2
    simpa only [e, hψφ, sub_zero] using h
  have hEq : (∫ x in Ioi (0 : ℝ), unrestrictedPotentialDensity ψ q Wq (x-y) * (d*W₀ x)) =
      ∫ x in Ioi (0 : ℝ), C * e x := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx' : 0 < x := hx
    have hneg : -(x-y) < 0 := by linarith
    dsimp only [unrestrictedPotentialDensity]
    rw [hWq.2.1 _ hneg, sub_zero]
    rw [show -(Phi ψ q)*(x-y) = Phi ψ q*y+(-Phi ψ q*x) by ring, Real.exp_add]
    dsimp [C,e]
    ring
  rw [← restrict_Ioi_eq_restrict_Ici, hEq, integral_const_mul, hE]
  dsimp [C]
  field_simp [hq.ne']
