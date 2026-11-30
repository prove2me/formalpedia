-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LCfRel.eqOn_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:27:44.583318+00:00
-- url     : https://prove2.me/submissions/86b2b348-889e-4794-9052-a28b132f083a

import Mathlib
import Definitions.hex_2f.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LCfRelA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Metric Complex
open scoped Topology NNReal ENNReal Real
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LCfRel
namespace PositivityTheory.Rg.Rsw.L.LCfRel
theorem _root_.solution {U : Set ℂ} (hUo : IsOpen U) (hU : ∃ τ : ℝ, {z : ℂ | τ < z.re} ⊆ U) (hpc : IsPreconnected U)
    {h g : ℂ → ℂ} (hh : DifferentiableOn ℂ h U) (hg : DifferentiableOn ℂ g U) (σ : ℝ)
    (e : ∀ z : ℂ, σ < z.re → h z = g z) : Set.EqOn h g U := by
  obtain ⟨τ, hτ⟩ := hU
  have hx : max τ σ < (((max τ σ + 1 : ℝ)) : ℂ).re := by simp
  have hxU : (((max τ σ + 1 : ℝ)) : ℂ) ∈ U := hτ (lt_of_le_of_lt (le_max_left _ _) hx)
  have ev : h =ᶠ[𝓝 (((max τ σ + 1 : ℝ)) : ℂ)] g := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hx] with w hw
    exact e w (lt_of_le_of_lt (le_max_right _ _) hw)
  exact (hh.analyticOnNhd hUo).eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd hUo) hpc hxU ev
end PositivityTheory.Rg.Rsw.L.LCfRel
