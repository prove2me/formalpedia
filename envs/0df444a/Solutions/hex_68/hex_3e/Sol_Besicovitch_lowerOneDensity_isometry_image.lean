-- Prove2me | solution 1 for Besicovitch.lowerOneDensity_isometry_image
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:20:52.511069+00:00
-- url     : https://prove2.me/submissions/36b9aec5-7fc6-4782-8fdf-a070ca579d45

module
public import Definitions.hex_dc.hex_8a.Def_Besicovitch_Rectifiability_Basic
public import Definitions.hex_39.hex_60.Def_Besicovitch_Rectifiability_Isometry

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal MeasureTheory
open Besicovitch
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
namespace Besicovitch
theorem _root_.solution {f : X → Y} (hf : Isometry f) (s : Set X) (x : X) :
    lowerOneDensity (f '' s) (f x) = lowerOneDensity s x := by
  unfold lowerOneDensity
  congr 1
  funext r
  congr 1
  rw [← hf.hausdorffMeasure_image (Or.inl (by norm_num)) (s ∩ Metric.ball x r)]
  rw [← hf.preimage_ball x r, image_inter_preimage]
end Besicovitch
