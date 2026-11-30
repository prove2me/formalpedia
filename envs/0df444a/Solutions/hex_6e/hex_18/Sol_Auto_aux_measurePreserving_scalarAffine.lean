-- Prove2me | solution 1 for Auto.aux_measurePreserving_scalarAffine
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:21:56.674305+00:00
-- url     : https://prove2.me/submissions/36f509ad-2336-4d13-8370-75b77ff861ee

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_c9.hex_29.Thm_Auto_aux_volume_preserving_prod_swap

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (d : ℕ) (c : RealVector d → ℝ)
    (hc : Continuous c) :
    MeasurePreserving (fun p : ℝ × RealVector d => (c p.2 - p.1, p.2))
      volume volume := by
  have hskewProd : MeasurePreserving
      (fun p : RealVector d × ℝ => (p.1, p.2 + c p.1))
      ((volume : Measure (RealVector d)).prod (volume : Measure ℝ))
      ((volume : Measure (RealVector d)).prod (volume : Measure ℝ)) := by
    have h := MeasurePreserving.skew_product
      (μa := (volume : Measure (RealVector d))) (μb := (volume : Measure (RealVector d)))
      (μc := (volume : Measure ℝ)) (μd := (volume : Measure ℝ))
      (g := fun p q => q + c p)
      (MeasurePreserving.id (volume : Measure (RealVector d)))
      (continuous_snd.add (hc.comp continuous_fst)).measurable
      (ae_of_all _ fun p => (measurePreserving_add_right (volume : Measure ℝ) (c p)).map_eq)
    simpa only [id_eq] using h
  have hskew : MeasurePreserving
      (fun p : RealVector d × ℝ => (p.1, p.2 + c p.1))
      (volume : Measure (RealVector d × ℝ)) (volume : Measure (RealVector d × ℝ)) := by
    simpa only [Measure.volume_eq_prod] using hskewProd
  have hswap₁ : MeasurePreserving
      (Prod.swap : ℝ × RealVector d → RealVector d × ℝ) volume volume := by
    simpa only [Measure.volume_eq_prod] using
      (aux_volume_preserving_prod_swap (volume : Measure ℝ) (volume : Measure (RealVector d)))
  have hswap₂ : MeasurePreserving
      (Prod.swap : RealVector d × ℝ → ℝ × RealVector d) volume volume := by
    simpa only [Measure.volume_eq_prod] using
      (aux_volume_preserving_prod_swap (volume : Measure (RealVector d)) (volume : Measure ℝ))
  have htranslation : MeasurePreserving
      (fun p : ℝ × RealVector d => (p.1 + c p.2, p.2)) volume volume := by
    convert hswap₂.comp (hskew.comp hswap₁) using 1; rfl
  have hnegProd : MeasurePreserving
      (Prod.map (fun q : ℝ => -q) (id : RealVector d → RealVector d))
      ((volume : Measure ℝ).prod (volume : Measure (RealVector d)))
      ((volume : Measure ℝ).prod (volume : Measure (RealVector d))) :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (MeasurePreserving.id (volume : Measure (RealVector d)))
  have hneg : MeasurePreserving
      (fun p : ℝ × RealVector d => (-p.1, p.2))
      (volume : Measure (ℝ × RealVector d)) (volume : Measure (ℝ × RealVector d)) := by
    convert hnegProd using 1 <;> rfl
  convert htranslation.comp hneg using 1
  funext p
  rcases p with ⟨q, t⟩
  apply Prod.ext
  · simp only [Function.comp_apply]
    ring
  · rfl
end Auto
