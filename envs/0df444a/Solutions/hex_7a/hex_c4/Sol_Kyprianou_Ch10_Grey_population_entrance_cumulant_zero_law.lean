-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.population_entrance_cumulant_zero_law
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T12:17:46.595218+00:00
-- url     : https://prove2.me/submissions/99b8ae1f-a2a3-4f9e-9bd0-9df41673437b

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_cf.hex_ea.Thm_Kyprianou_Ch10_Grey_laplace_parameter_infinity_recovers_zero_mass
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (hY : HasIdentifiedMechanism Y T) (t : Time)
    (hp : 0 < Y.law 1 {w | Y.process t w = 0}) :
    let a := (Y.law 1 {w | Y.process t w = 0}).toReal
    let v := Real.toNNReal (-Real.log a)
    ∀ x : Time, Y.law x {w | Y.process t w = 0} = ENNReal.ofReal (Real.exp (-((v : ℝ)*(x : ℝ)))) := by
  let B := {w | Y.process t w = 0}
  let a := (Y.law 1 B).toReal
  let v := Real.toNNReal (-Real.log a)
  letI : IsProbabilityMeasure (Y.law 1) := Y.probability 1
  have hOne : Y.law 1 B ≠ ⊤ := measure_ne_top _ _
  have ha0 : 0 < a := ENNReal.toReal_pos hp.ne' hOne
  have ha1 : a ≤ 1 := by
    change (Y.law 1 B).toReal ≤ (1 : Mass).toReal
    exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  have hv : (v : ℝ) = -Real.log a := Real.coe_toNNReal _ (neg_nonneg.mpr (Real.log_nonpos ha0.le ha1))
  obtain ⟨u,hu,hL⟩ := hY
  have hL1 : Tendsto (fun θ => (laplace Y 1 t θ).toReal) atTop (nhds a) :=
    (ENNReal.continuousAt_toReal hOne).tendsto.comp
      (Kyprianou.Ch10.Grey.laplace_parameter_infinity_recovers_zero_mass Y 1 t)
  change ∀ x : Time, Y.law x B = ENNReal.ofReal (Real.exp (-((v : ℝ)*(x : ℝ))))
  intro x
  have hr := (Real.continuous_rpow_const (q := (x : ℝ)) x.coe_nonneg).continuousAt.tendsto.comp hL1
  have hr' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hr
  have hEq (q : Time) : laplace Y x t q = ENNReal.ofReal ((laplace Y 1 t q).toReal ^ (x : ℝ)) := by
    rw [hL x t q,hL 1 t q]
    have hn := (hu.2 _ t.coe_nonneg q).1
    simp only [expNegMass,ENNReal.coe_ne_top,if_false,ENNReal.coe_toReal,NNReal.coe_one,
      Real.coe_toNNReal _ hn,mul_one,ENNReal.toReal_ofReal (Real.exp_pos _).le]
    rw [← neg_mul,Real.exp_mul]
  have hX : Tendsto (laplace Y x t) atTop (nhds (ENNReal.ofReal (a ^ (x : ℝ)))) :=
    hr'.congr' (Eventually.of_forall fun q => (hEq q).symm)
  have he := tendsto_nhds_unique
    (Kyprianou.Ch10.Grey.laplace_parameter_infinity_recovers_zero_mass Y x t) hX
  change Y.law x B = _
  rw [he,hv,Real.rpow_def_of_pos ha0]
  all_goals congr 2 <;> ring
