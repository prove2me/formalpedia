-- Prove2me | solution 1 for Annulus.relWidthMeasure_plank
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:27:29.248656+00:00
-- url     : https://prove2.me/submissions/dbda148c-8eea-444c-b0dc-d0378e5a6eac

module
public import Mathlib
public import Definitions.hex_67.hex_b6.Def_PlanksLean_Annulus
public import Theorems.hex_0e.hex_43.Thm_Annulus_relWidthMeasure_carrier_eq_coordSlab
public import Theorems.hex_e9.hex_b3.Thm_P2M_Annulus_relWidthMeasure_coordSlab__f867d7c3d09b

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution (P : Plank) (ha : -1 ≤ P.a) (hb : P.b ≤ 1) :
    relWidthMeasure P.carrier = ENNReal.ofReal (P.width / 2) := by
  rw [relWidthMeasure_carrier_eq_coordSlab, relWidthMeasure_coordSlab']
  have hvol : volume (Ioo (-1 : ℝ) 1 ∩ Icc P.a P.b) = ENNReal.ofReal (P.b - P.a) := by
    apply le_antisymm
    · exact (measure_mono inter_subset_right).trans (by rw [Real.volume_Icc])
    · rw [← Real.volume_Ioo]
      refine measure_mono (fun t ht => ⟨⟨?_, ?_⟩, ht.1.le, ht.2.le⟩) <;>
        linarith [ht.1, ht.2]
  rw [hvol, ← ENNReal.ofReal_mul (by norm_num), Plank.width]
  congr 1; ring
end Annulus
