-- Prove2me | solution 1 for contDiffAt_reflPot_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:10:10.349929+00:00
-- url     : https://prove2.me/submissions/ecb1cb49-f574-4bb9-8a75-bbfbeba8a42e

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_3a.hex_6b.Thm_BddSupp_contDiff_logPot
public import Theorems.hex_73.hex_94.Thm_reflPot_eq_of_ne

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate
variable {F : ℂ → ℝ} {M ρ : ℝ}
theorem _root_.solution (hf : BddSupp F M ρ) {w : ℂ} (hw : w ≠ 0) :
    ContDiffAt ℝ 1 (reflPot F) w := by
  have hev : reflPot F =ᶠ[𝓝 w] fun x => Real.log ‖x‖ * (∫ η, F η) + logPot F ((conj x)⁻¹) := by
    filter_upwards [isOpen_ne.mem_nhds hw] with x hx
    exact reflPot_eq_of_ne hf hx
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  refine ContDiffAt.add ?_ ?_
  · exact ((Real.contDiffAt_log.2 (norm_ne_zero_iff.2 hw)).comp w (contDiffAt_norm ℝ hw)).mul
      contDiffAt_const
  · have hc : conj w ≠ 0 := by simpa using hw
    have h1 : ContDiffAt ℝ 1 (fun x : ℂ => (conj x)⁻¹) w :=
      (contDiffAt_inv ℝ hc).comp w Complex.conjCLE.contDiff.contDiffAt
    exact hf.contDiff_logPot.contDiffAt.comp w h1
