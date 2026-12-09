-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.cutoffReducesNegativeJumpGenerator
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T04:05:28.032582+00:00
-- url     : https://prove2.me/submissions/7013e268-915b-4aa3-9fe5-c90797caa4d4

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (f g : ℝ → ℝ) (x : ℝ) (hfg : g ≤ f)
    (heq : g =ᶠ[𝓝 x] f)
    (hf : L.GeneratorIntegrable f x) (hg : L.GeneratorIntegrable g x) :
    L.generator g x ≤ L.generator f x := by
  have hd : deriv g x = deriv f x := heq.deriv_eq
  have hdd : iteratedDeriv 2 g x = iteratedDeriv 2 f x := heq.iteratedDeriv_eq 2
  have hv : g x = f x := heq.eq_of_nhds
  unfold SpectrallyNegativeLevy.generator
  rw [hd,hdd]
  apply add_le_add_right
  apply integral_mono hg hf
  intro z
  simp only [SpectrallyNegativeLevy.generatorIntegrand,hd,hv]
  linarith [hfg (x+z)]
