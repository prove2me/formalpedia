-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.original_driver_raw_laplace_from_independent_killing
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T12:19:04.018094+00:00
-- url     : https://prove2.me/submissions/2d50dd81-92ab-42aa-a9d9-33983ffc5c1c

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Ring

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem solution {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (kill : Ω → Mass) (T : Mechanism.Parameters) (x : ℝ)
    (hM : Measurable kill) (hI : IndependentKilling X kill)
    (hE : Killing.HasExponentialKilling (X.law x) kill T.killing)
    (hK : HasKilledLaplaceExponent X kill T) :
    ∀ t q : Time,
      (∫⁻ w, ENNReal.ofReal (Real.exp (-((q : ℝ) * (X.path t w - x)))) ∂X.law x) =
        ENNReal.ofReal (Real.exp ((t : ℝ) * (Mechanism.psi T q + (T.killing : ℝ)))) := by
  intro t q
  let a : Mass → Mass := ({v : Mass | (t : Mass) < v} : Set Mass).indicator (fun _ => 1)
  let b : (Time → ℝ) → Mass := fun p => ENNReal.ofReal (Real.exp (-((q : ℝ) * (p t - x))))
  let P := fun w : Ω => fun s : Time => X.path s w
  have ha : Measurable a := measurable_const.indicator measurableSet_Ioi
  have hb : Measurable b := by
    have hpt : Measurable (fun p : Time → ℝ => p t) := measurable_pi_apply t
    have hp : Measurable (fun p : Time → ℝ => p t - x) := hpt.sub_const x
    have hc : Measurable (fun _ : Time → ℝ => (q : ℝ)) := measurable_const
    have hn : Measurable (fun p : Time → ℝ => -((q : ℝ) * (p t - x))) := (hc.mul hp).neg
    exact (Real.continuous_exp.measurable.comp hn).ennreal_ofReal
  have hP : Measurable P := measurable_pi_lambda _ X.coordinate_measurable
  have hInd : IndepFun kill P (X.law x) := hI x
  have hfactor := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
    (ha.comp hM) (hb.comp hP) (hInd.comp ha hb)
  have heq : (∫⁻ w, ((a ∘ kill) * (b ∘ P)) w ∂X.law x) =
      ENNReal.ofReal (Real.exp ((t : ℝ) * Mechanism.psi T q)) := by
    rw [← hK x t q]
    apply lintegral_congr
    intro w
    by_cases h : (t : Mass) < kill w <;> simp [a,b,P,h]
  have hs : (∫⁻ w, (a ∘ kill) w ∂X.law x) = ENNReal.ofReal (Real.exp (-((T.killing : ℝ) * (t : ℝ)))) := by
    rw [← hE t]
    have hm : MeasurableSet {w | (t : Mass) < kill w} := measurableSet_Ioi.preimage hM
    rw [← lintegral_indicator_one hm]
    apply lintegral_congr
    intro w
    by_cases h : (t : Mass) < kill w <;> simp [a,h]
  rw [hs] at hfactor
  have hpos : ENNReal.ofReal (Real.exp (-((T.killing : ℝ) * (t : ℝ)))) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  apply (ENNReal.mul_right_inj hpos ENNReal.ofReal_ne_top).1
  calc
    _ = ENNReal.ofReal (Real.exp ((t : ℝ) * Mechanism.psi T q)) := hfactor.symm.trans heq
    _ = _ := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 2
      ring
