-- Prove2me | solution 1 for Mata2024.Bridges.transferDensityAtUpperEndpoint
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:44:09.705139+00:00
-- url     : https://prove2.me/submissions/98690d01-ebaf-4a3a-addf-635f6c94db41

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (f g d : ℝ→ℝ) (b : ℝ) (hb : 0<b)
    (he : EqOn f g (Ioo 0 b))
    (hf : ContinuousWithinAt f (Iio b) b) (hg : ContinuousWithinAt g (Iio b) b)
    (hD : DensityOn g d (Ioc 0 b)) (hd : ContinuousOn d (Ioc 0 b)) :
    DensityOn f d (Ioc 0 b) ∧
      ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) b), ContinuousWithinAt d (Ioc 0 b) x := by
  have H : f b=g b := by
    have E : f =ᶠ[𝓝[<] b] g := by
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds hb)] with x hx hx'
      exact he ⟨hx',hx⟩
    exact tendsto_nhds_unique hf (hg.congr' E.symm)
  have he' : EqOn f g (Ioc 0 b) := fun x hx => by
    rcases hx.2.eq_or_lt with heq|hl
    · simpa only [heq] using H
    · exact he ⟨hx.1,hl⟩
  refine ⟨⟨hD.1,hD.2.1,?_⟩,(ae_restrict_mem measurableSet_Ioc).mono hd⟩
  intro x hx y hy hxy
  rw [he' hx,he' hy]
  exact hD.2.2 x hx y hy hxy
