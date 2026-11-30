-- Prove2me | solution 1 for Annulus.le_volume_of_frame_rect
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:19:16.674739+00:00
-- url     : https://prove2.me/submissions/77b64e6b-0ef1-4c99-8173-8c39e8ec0020

module
public import Definitions.hex_b3.hex_15.Def_PlanksLean_Overlap_Defs
public import Definitions.hex_d6.hex_ee.Def_PlanksLean_Overlap_Geometry
public import Theorems.hex_8e.hex_5a.Thm_Annulus_volume_eq_frame_preimage


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution {c e : Plane} (he : ‖e‖ = 1) {S : Set Plane} {a b a' b' : ℝ}
    (hab : a ≤ b) (hS : ∀ p : ℝ × ℝ, p.1 ∈ Icc a b → p.2 ∈ Icc a' b' → frame c e p ∈ S) :
    ENNReal.ofReal ((b - a) * (b' - a')) ≤ volume S := by
  rw [volume_eq_frame_preimage c e he S]
  calc ENNReal.ofReal ((b - a) * (b' - a')) ≤ volume (Icc a b ×ˢ Icc a' b') := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
          ← ENNReal.ofReal_mul (by linarith)]
    _ ≤ volume (frame c e ⁻¹' S) := measure_mono fun p hp => hS p hp.1 hp.2
end Annulus
