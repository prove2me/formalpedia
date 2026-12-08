-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.shiftedScaleLaplaceIntegrable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:37:51.109495+00:00
-- url     : https://prove2.me/submissions/ea4a78c6-3022-4733-ab8d-a6108957e6a4

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic
open MeasureTheory Set
set_option autoImplicit false

theorem solution (W : ℝ → ℝ) (θ b : ℝ) (hb : 0 ≤ b)
    (hLap : IntegrableOn (fun y : ℝ => Real.exp (-θ*y)*W y) (Ioi 0)) :
    IntegrableOn (fun y : ℝ => Real.exp (-θ*y)*W (b+y)) (Ioi 0) := by
  let f (z : ℝ) := Real.exp (-θ*z)*W z
  let m (y : ℝ) := y+b
  have hEmb : MeasurableEmbedding m :=
    (Homeomorph.addRight b).isClosedEmbedding.measurableEmbedding
  have hPres : MeasurePreserving m volume volume := measurePreserving_add_right volume b
  have hEq : m ⁻¹' Ioi b = Ioi 0 := by ext y; simp [m]
  have hI : IntegrableOn (f∘m) (Ioi 0) := by
    rw [← hEq]
    exact (hPres.integrableOn_comp_preimage hEmb).2 (hLap.mono_set (Ioi_subset_Ioi hb))
  have hI' : IntegrableOn (fun y => Real.exp (θ*b)*(f∘m) y) (Ioi 0) :=
    hI.const_mul (Real.exp (θ*b))
  refine hI'.congr_fun ?_ measurableSet_Ioi
  intro y _
  change Real.exp (θ*b)*(Real.exp (-θ*(y+b))*W (y+b)) = Real.exp (-θ*y)*W (b+y)
  rw [← mul_assoc,← Real.exp_add,show θ*b + -θ*(y+b) = -θ*y by ring,add_comm y b]
