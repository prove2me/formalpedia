-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.result_10_3_weakened
-- status  : ACCEPTED   (disprove)
-- author  : @pageman
-- created : 2026-12-08T20:00:36.101676+00:00
-- url     : https://prove2.me/submissions/12e8bc32-e088-47bc-af64-c954236b7966

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
-- CARD-PREAMBLE-END

private noncomputable def decline : CSBPRaw Time where
  process t ω := (ω : Mass) * ENNReal.ofReal (Real.exp (-(t : ℝ)))
  law := Measure.dirac
  probability _ := inferInstance
  measurable_coordinate t := ENNReal.continuous_coe.measurable.mul measurable_const
  starts_at x := by simp

private def killMechanism : Mechanism.Parameters where
  killing := 1
  drift := 0
  gaussianVariance := 0
  jumps := 0
  no_zero_atom := by simp
  second_order_integrable := by simp

private theorem psi_kill (θ : Time) : Mechanism.psi killMechanism θ = -1 := by
  simp [Mechanism.psi, killMechanism]

private theorem recip_kill (θ : Time) : reciprocalAbsMechanism killMechanism θ = 1 := by
  simp [reciprocalAbsMechanism, psi_kill]

private theorem conservative_decline : ConservativePopulation decline := by
  intro x t
  show (Measure.dirac x) {ω : Time | decline.process t ω ≠ ⊤} = 1
  refine Measure.dirac_apply_of_mem ?_
  refine Set.mem_ofPred.2 ?_
  simp [decline, ENNReal.mul_ne_top, ENNReal.coe_ne_top, ENNReal.ofReal_ne_top]

theorem solution :
    ¬ (∀ (Ω : Type) (m : MeasurableSpace Ω),
        letI : MeasurableSpace Ω := m
        ∀ (Y : Kyprianou.Ch10.CSBPRaw Ω) (T : Kyprianou.Ch10.Mechanism.Parameters),
          Kyprianou.Ch10.ConservativePopulation Y →
            Kyprianou.Ch10.GreyNearZeroDivergence T) := by
  classical
  intro H
  have h := H Time (inferInstance : MeasurableSpace Time) decline killMechanism
  have htop : (∫⁻ s in Set.Ioc (0 : ℝ) (1 : ℝ),
      reciprocalAbsMechanism killMechanism s.toNNReal ∂ (volume : Measure ℝ)) = ⊤ :=
    h conservative_decline 1 (by norm_num)
  have hne : (∫⁻ s in Set.Ioc (0 : ℝ) (1 : ℝ),
      reciprocalAbsMechanism killMechanism s.toNNReal ∂ (volume : Measure ℝ)) = 1 := by
    have h1 : ∀ θ : Time, reciprocalAbsMechanism killMechanism θ = 1 := recip_kill
    have heq : (fun s : ℝ => reciprocalAbsMechanism killMechanism s.toNNReal)
        = (fun _ => (1 : ℝ≥0∞)) := by
      funext s
      exact h1 s.toNNReal
    rw [heq, setLIntegral_one, Real.volume_Ioc]
    simp
  rw [htop] at hne
  norm_num at hne
