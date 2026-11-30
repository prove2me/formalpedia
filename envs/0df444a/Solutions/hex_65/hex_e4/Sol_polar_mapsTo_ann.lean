-- Prove2me | solution 1 for polar_mapsTo_ann
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:31:44.497307+00:00
-- url     : https://prove2.me/submissions/a8830d5c-6100-4eb0-8345-6c1909232aca

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_66.hex_3d.Thm_polar_mem_annulus

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
variable {k a b : ℝ} {ψ : ℂ → ℂ}
theorem _root_.solution {ρ δ : ℝ} (ha : 0 ≤ a) (h0 : a < ρ - δ) (h1 : ρ + δ < b) :
    MapsTo (fun p : ℝ × ℝ => (p.1 : ℂ) * cexp (p.2 * I)) (Icc (ρ - δ) (ρ + δ) ×ˢ Icc 0 (2 * π))
      (annulus a b) := by
  intro p hp
  refine polar_mem_annulus p.2 ?_
  rw [abs_of_pos (by linarith [hp.1.1])]
  exact ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
