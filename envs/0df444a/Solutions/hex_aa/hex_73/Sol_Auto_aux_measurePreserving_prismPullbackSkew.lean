-- Prove2me | solution 1 for Auto.aux_measurePreserving_prismPullbackSkew
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:35:16.443453+00:00
-- url     : https://prove2.me/submissions/200ddec0-4752-44f4-b9cf-22de059bffe8

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_dc.hex_ef.Thm_Auto_aux_measurePreserving_prismPullback
public import Theorems.hex_a8.hex_4b.Thm_Auto_aux_measurable_prismPullback

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n k : ℕ) (hkn : k ≤ n)
    (h : Fin k → Fin 2) (i : Fin (n - k + 1)) :
    MeasurePreserving
      (fun p : (RealVector k × ℝ) × RealVector n =>
        (p.1, aux_prismPullback n k hkn h i p.1.1 p.1.2 p.2)) volume volume := by
  change MeasurePreserving _
    ((volume : Measure (RealVector k × ℝ)).prod (volume : Measure (RealVector n)))
    ((volume : Measure (RealVector k × ℝ)).prod (volume : Measure (RealVector n)))
  let g : (RealVector k × ℝ) → RealVector n → RealVector n := fun p z =>
    aux_prismPullback n k hkn h i p.1 p.2 z
  have hg : Measurable (Function.uncurry g) := by
    simpa [g] using aux_measurable_prismPullback n k hkn h i
  have hskew := MeasurePreserving.skew_product
    (μa := (volume : Measure (RealVector k × ℝ)))
    (μb := (volume : Measure (RealVector k × ℝ)))
    (μc := (volume : Measure (RealVector n)))
    (μd := (volume : Measure (RealVector n)))
    (g := g) (MeasurePreserving.id (volume : Measure (RealVector k × ℝ))) hg
    (ae_of_all _ fun p =>
      (aux_measurePreserving_prismPullback n k hkn h i p.1 p.2).map_eq)
  simpa [g, id_eq] using hskew
end Auto
