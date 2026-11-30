-- Prove2me | solution 1 for Auto.aux_measurePreserving_singlyCancellativeLiftA2_rawToTarget
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:35:48.564078+00:00
-- url     : https://prove2.me/submissions/c78ebe10-0568-4cd5-aac9-42a1738949d5

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_36.hex_1e.Thm_Auto_aux_measurePreserving_fourBlockReorder
public import Theorems.hex_8a.hex_7a.Thm_Auto_aux_measurePreserving_prismCoordinates
public import Theorems.hex_66.hex_61.Thm_Auto_aux_measurePreserving_singlyCancellativeB2Reorder
public import Theorems.hex_1d.hex_51.Thm_Auto_aux_measurePreserving_singlyCancellativeLiftA2_newPrismTailEquiv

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
    MeasurePreserving (aux_singlyCancellativeLiftA2_rawToTarget k d) volume volume := by
  let N := k + 1 + d
  let U := RealVector (k + 1)
  let Y := U × U
  let T := RealVector (N - (k + 1) + 1)
  let e1 : ((U × ℝ) × ℝ) × RealVector N → (U × (ℝ × RealVector N)) × ℝ :=
    (aux_fourBlockReorder (k + 1) N).symm
  let e2 := Prod.map (aux_prismCoordinates N (k + 1) (by omega)) (id : ℝ → ℝ)
  let e3 : (Y × T) × ℝ → Y × (ℝ × T) :=
    (aux_singlyCancellativeB2Reorder (k + 1) (N - (k + 1) + 1)).symm
  let e4 : Y × (ℝ × T) → (Y × ℝ) × T := MeasurableEquiv.prodAssoc.symm
  let e5 : (Y × ℝ) × T → (Y × ℝ) × RealVector (d + 1) :=
    Prod.map (id : Y × ℝ → Y × ℝ)
      (aux_singlyCancellativeLiftA2_newPrismTailEquiv k d).symm
  have h1 : MeasurePreserving e1 volume volume :=
    (aux_measurePreserving_fourBlockReorder (k + 1) N).symm _
  have h2 : MeasurePreserving e2 volume volume := by
    dsimp [e2]
    simpa only [Measure.volume_eq_prod, id_eq] using
      (aux_measurePreserving_prismCoordinates N (k + 1) (by omega)).prod
        (MeasurePreserving.id (volume : Measure ℝ))
  have h3 : MeasurePreserving e3 volume volume :=
    (aux_measurePreserving_singlyCancellativeB2Reorder (k + 1)
      (N - (k + 1) + 1)).symm _
  have h4 : MeasurePreserving e4 volume volume :=
    (volume_preserving_prodAssoc
      (α₁ := Y) (β₁ := ℝ) (γ₁ := T)).symm
  have h5 : MeasurePreserving e5 volume volume := by
    dsimp [e5]
    simpa only [Measure.volume_eq_prod, id_eq] using
      (MeasurePreserving.id (volume : Measure (Y × ℝ))).prod
        ((aux_measurePreserving_singlyCancellativeLiftA2_newPrismTailEquiv k d).symm _)
  change MeasurePreserving (e5 ∘ e4 ∘ e3 ∘ e2 ∘ e1) volume volume
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))
end Auto
