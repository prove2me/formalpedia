-- Prove2me | solution 1 for Kyprianou.Ch10.Round21.one_tilted_measure_forces_equal_tilts
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-08T03:34:17.356119+00:00
-- url     : https://prove2.me/submissions/0a4bcdcb-aafa-4040-93b8-b4f47bd5fb4e

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (populationDensity)

/-- Defect certificate DC-7: the single-measure interface cannot carry a
time-indexed family.  If one measure is the size-biased density tilt at every
time, then that measure is the original law, and therefore every tilt is the
original law: all the tilts coincide and the conditioning is trivial. -/
theorem solution :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := m
    ∀ (Y : CSBPRaw Ω) (ρ : ℝ) (x : Time) (C : Conditioning.CandidateLaw Ω), 0 < x →
      (∀ (t : Time) (A : Set Ω), MeasurableSet A →
        C.tilted A = ∫⁻ ω in A, populationDensity Y ρ x t ω ∂ Y.law x) →
      (C.tilted = Y.law x) ∧
      (∀ t : Time, (Y.law x).withDensity (populationDensity Y ρ x t) = Y.law x) := by
  intro Ω m
  letI mΩ : MeasurableSpace Ω := m
  intro Y ρ x C hx h
  letI : IsProbabilityMeasure (Y.law x) := Y.probability x
  -- (1) the single tilted measure is the density tilt at every time
  have htilt (t : Time) : C.tilted = (Y.law x).withDensity (populationDensity Y ρ x t) := by
    refine Measure.ext fun A hA => ?_
    rw [h t A hA]
    exact (withDensity_apply (populationDensity Y ρ x t) hA).symm
  -- (2) at time zero the population starts at x, almost surely
  have hS : MeasurableSet {ω : Ω | Y.process 0 ω = (x : Mass)} :=
    measurableSet_eq_fun (Y.measurable_coordinate 0)
      (measurable_const : Measurable (fun _ : Ω => (x : Mass)))
  have hcompl : (Y.law x) {ω : Ω | Y.process 0 ω ≠ (x : Mass)} = 0 := by
    have hset : {ω : Ω | Y.process 0 ω ≠ (x : Mass)} =
        ({ω : Ω | Y.process 0 ω = (x : Mass)})ᶜ := by
      ext ω
      simp
    rw [hset, prob_compl_eq_one_sub hS, Y.starts_at x]
    simp
  have hzero : ∀ᵐ ω ∂Y.law x, Y.process 0 ω = (x : Mass) := by
    rw [ae_iff]
    exact hcompl
  -- (3) so the density tilt at time zero is one, almost surely
  have hone : populationDensity Y ρ x 0 =ᵐ[Y.law x] 1 := by
    filter_upwards [hzero] with ω hω
    have hx' : (0 : ℝ) < (x : ℝ) := NNReal.coe_pos.mpr hx
    have htoReal : ((x : Mass).toReal) = (x : ℝ) := by
      rw [ENNReal.toReal, ENNReal.toNNReal_coe]
    rw [populationDensity, hω]
    rw [show Real.exp (ρ * ((0 : Time) : ℝ)) = 1 by
      rw [show (ρ * ((0 : Time) : ℝ)) = 0 by simp, Real.exp_zero]]
    rw [htoReal]
    rw [one_mul]
    rw [div_self (ne_of_gt hx')]
    simp
  -- (4) hence the single tilted measure is the original law
  have hz : C.tilted = Y.law x := by
    rw [htilt 0, withDensity_congr_ae hone, withDensity_one]
  refine ⟨hz, fun t => ?_⟩
  exact (htilt t).symm.trans hz
