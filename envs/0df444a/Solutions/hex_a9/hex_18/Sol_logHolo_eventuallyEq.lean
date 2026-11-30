-- Prove2me | solution 1 for logHolo_eventuallyEq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:05:32.229603+00:00
-- url     : https://prove2.me/submissions/0b473614-3a1b-4cfb-8674-17f689f3681b

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_48.hex_bc.Thm_logHolo_eq_re

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
variable {G : ℂ → ℝ} {a : ℂ → ℂ} {A r : ℝ} {c : ℂ}
theorem _root_.solution (hG : Integrable G) (ha : Measurable a) (hA : ∀ η, ‖a η‖ ≤ A)
    (hrA : r * A < 1) {w : ℂ} (hw : w ∈ ball c r) :
    logHolo G a c =ᶠ[𝓝 w] fun x => (logHoloC G a c x).re :=
  Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) fun _ hx => logHolo_eq_re hG ha hA hrA hx
