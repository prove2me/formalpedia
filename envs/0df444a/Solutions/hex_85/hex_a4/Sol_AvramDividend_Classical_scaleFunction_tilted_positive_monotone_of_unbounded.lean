-- Prove2me | solution 1 for AvramDividend.Classical.scaleFunction_tilted_positive_monotone_of_unbounded
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-06T23:19:01.055669+00:00
-- url     : https://prove2.me/submissions/e7ea9293-dc9a-4353-be0a-5d44a0afa9fa

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Theorems.hex_cc.hex_84.Thm_AvramDividend_Classical_unbounded_tilted_cumulative_laplace_representation
import Theorems.hex_02.hex_d5.Thm_AvramDividend_Classical_positive_tilted_of_laplace_cumulative_identification_full_support

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
open AvramDividend.Classical

/-- Unbounded-variation tilted positivity, reduced to an exact stochastic
cumulative ladder-potential representation with positive mass above zero. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hbv : ¬ X.BoundedVariation) :
    (∀ x : ℝ, 0 < x → 0 < W x) ∧
      ∃ φ : ℝ, 0 < φ ∧
        MonotoneOn (fun x : ℝ => Real.exp (-φ * x) * W x) (Ioi 0) := by
  obtain ⟨β, φ, b, hφ, hfin, hmass, hlap⟩ :=
    unbounded_tilted_cumulative_laplace_representation
      X hX q hq W hW hbv
  have hcontW : ContinuousOn W (Ioi (0 : ℝ)) := by
    apply (hW.2.2.1).mono
    intro x hx
    exact Set.mem_Ici.mpr (le_of_lt hx)
  have hcontExp : Continuous (fun x : ℝ => Real.exp (-φ * x)) := by
    fun_prop
  have htiltcont :
      ContinuousOn (fun x : ℝ => Real.exp (-φ * x) * W x) (Ioi 0) :=
    hcontExp.continuousOn.mul hcontW
  have htiltnonneg : ∀ x : ℝ, 0 < x →
      0 ≤ Real.exp (-φ * x) * W x := by
    intro x hx
    have hexp : 0 ≤ Real.exp (-φ * x) := by positivity
    exact mul_nonneg hexp (hW.2.1 x hx.le)
  obtain ⟨hpos, hmono⟩ :=
    positive_tilted_of_laplace_cumulative_identification_full_support
      β φ b hφ hfin hmass W htiltcont htiltnonneg hlap
  exact ⟨hpos, φ, hφ, hmono⟩
