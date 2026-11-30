-- Prove2me | solution 1 for Auto.aux_measurePreserving_singlyCancellativeA2CoordinatesGrouped
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:51:29.244368+00:00
-- url     : https://prove2.me/submissions/6d844265-c932-484c-83b5-62f7473a15ee

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_fb.hex_cd.Thm_Auto_aux_measurePreserving_singlyCancellativeA2GroupedReorder
public import Theorems.hex_3a.hex_0e.Thm_Auto_aux_measurePreserving_singlyCancellativeA2GroupedLastCoordinateMap

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k d : ℕ) :
    MeasurePreserving (aux_singlyCancellativeA2CoordinatesGrouped k d) volume volume := by
  let B := ((RealVector k × ℝ) × (RealVector k × ℝ)) × RealVector (d + 1)
  let c : B → ℝ := fun b => b.1.1.2
  have hc : Continuous c := by
    dsimp [c]
    exact continuous_snd.comp (continuous_fst.comp continuous_fst)
  have hshearProd : MeasurePreserving
      (fun p : B × ℝ => (p.1, c p.1 - p.2))
      ((volume : Measure B).prod (volume : Measure ℝ))
      ((volume : Measure B).prod (volume : Measure ℝ)) := by
    have h := MeasurePreserving.skew_product
      (μa := (volume : Measure B)) (μb := (volume : Measure B))
      (μc := (volume : Measure ℝ)) (μd := (volume : Measure ℝ))
      (g := fun b t => c b - t)
      (MeasurePreserving.id (volume : Measure B))
      ((hc.comp continuous_fst).sub continuous_snd).measurable
      (ae_of_all _ fun b => by
        have hneg : MeasurePreserving (fun t : ℝ => -t) volume volume :=
          Measure.measurePreserving_neg (volume : Measure ℝ)
        have hadd : MeasurePreserving (fun t : ℝ => c b + t) volume volume :=
          measurePreserving_add_left (volume : Measure ℝ) (c b)
        have hreflect : MeasurePreserving (fun t : ℝ => c b - t) volume volume := by
          convert hadd.comp hneg using 1
          funext t
          simp only [Function.comp_apply]
          ring
        exact hreflect.map_eq)
    simpa only [id_eq] using h
  have hshear : MeasurePreserving
      (fun p : B × ℝ => (p.1, c p.1 - p.2))
      (volume : Measure (B × ℝ)) (volume : Measure (B × ℝ)) := by
    simpa only [Measure.volume_eq_prod] using hshearProd
  have htotal := (aux_measurePreserving_singlyCancellativeA2GroupedLastCoordinateMap k d).comp
    ((aux_measurePreserving_singlyCancellativeA2GroupedReorder k d).comp hshear)
  convert htotal using 1
  funext p
  rcases p with ⟨⟨⟨a0, a1⟩, x⟩, t⟩
  rcases a0 with ⟨y0, r0⟩
  rcases a1 with ⟨y1, r1⟩
  rfl
end Auto
