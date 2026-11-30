-- Prove2me | solution 1 for pullback_inj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:44:24.658747+00:00
-- url     : https://prove2.me/submissions/2d2e903b-a6cf-45d0-95ff-201ba46041ac

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_18.hex_d4.Thm_pullbackLin_apply

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
variable {Ω Ω' : Set ℂ} {Φ Ψ : ℂ → ℂ}
theorem _root_.solution (hΨmaps : MapsTo Ψ Ω' Ω) (hΦΨ : ∀ w ∈ Ω', Φ (Ψ w) = w) {u : ℂ → ℝ}
    (hu : u ∈ testFunctions Ω') (h0 : pullbackLin Ω Φ u = 0) : u = 0 := by
  funext w
  by_cases hw : w ∈ Ω'
  · have := congrFun h0 (Ψ w)
    rw [pullbackLin_apply, Set.indicator_of_mem (hΨmaps hw), hΦΨ w hw] at this
    exact this
  · exact image_eq_zero_of_notMem_tsupport (fun h => hw (hu.2.2 h))
