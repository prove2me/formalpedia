-- Prove2me | solution 1 for Auto.aux_measurePreserving_scalarCauchyShear
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:08:58.930644+00:00
-- url     : https://prove2.me/submissions/4bca062e-d8eb-4b36-95d0-837d452b1eb5

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_c9.hex_29.Thm_Auto_aux_volume_preserving_prod_swap


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution :
    MeasurePreserving (fun p : ℝ × ℝ => (p.2, p.1 - p.2)) volume volume := by
  have hswap : MeasurePreserving
      (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := by
    exact aux_volume_preserving_prod_swap (volume : Measure ℝ) (volume : Measure ℝ)
  have hshear : MeasurePreserving (fun p : ℝ × ℝ => (p.1, p.2 - p.1)) volume volume := by
    change MeasurePreserving (fun p : ℝ × ℝ => (p.1, p.2 - p.1))
      ((volume : Measure ℝ).prod (volume : Measure ℝ))
      ((volume : Measure ℝ).prod (volume : Measure ℝ))
    refine MeasurePreserving.skew_product
      (μa := (volume : Measure ℝ)) (μb := (volume : Measure ℝ))
      (μc := (volume : Measure ℝ)) (μd := (volume : Measure ℝ))
      (f := id) (g := fun p t => t - p)
      (MeasurePreserving.id (volume : Measure ℝ)) ?_ ?_
    · exact (continuous_snd.sub continuous_fst).measurable
    · filter_upwards [] with p
      simpa [sub_eq_add_neg] using
        (measurePreserving_add_right (volume : Measure ℝ) (-p)).map_eq
  change MeasurePreserving (fun p : ℝ × ℝ => (p.2, p.1 - p.2)) volume volume
  exact hshear.comp hswap
end Auto
