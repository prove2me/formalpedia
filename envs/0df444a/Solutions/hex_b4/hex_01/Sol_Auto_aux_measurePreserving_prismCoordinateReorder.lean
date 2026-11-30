-- Prove2me | solution 1 for Auto.aux_measurePreserving_prismCoordinateReorder
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:07:39.733305+00:00
-- url     : https://prove2.me/submissions/4244edb5-17b6-4400-a7bc-f515639b6de7

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_c9.hex_29.Thm_Auto_aux_volume_preserving_prod_swap
public import Theorems.hex_e5.hex_31.Thm_Auto_aux_measurePreserving_prismInnerReorder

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
    MeasurePreserving (aux_prismCoordinateReorderEquiv k d) volume volume := by
  have h₁ : MeasurePreserving
      (MeasurableEquiv.prodAssoc.symm :
        RealVector k × (ℝ × (RealVector k × RealVector d)) ≃ᵐ
          (RealVector k × ℝ) × (RealVector k × RealVector d)) volume volume :=
    (volume_preserving_prodAssoc (α₁ := RealVector k) (β₁ := ℝ)
      (γ₁ := RealVector k × RealVector d)).symm
  have h₂ : MeasurePreserving
      (MeasurableEquiv.prodComm :
        (RealVector k × ℝ) × (RealVector k × RealVector d) ≃ᵐ
          (RealVector k × RealVector d) × (RealVector k × ℝ)) volume volume := by
    change MeasurePreserving
      (Prod.swap : (RealVector k × ℝ) × (RealVector k × RealVector d) →
        (RealVector k × RealVector d) × (RealVector k × ℝ)) volume volume
    simpa only [Measure.volume_eq_prod] using
      aux_volume_preserving_prod_swap
        (volume : Measure (RealVector k × ℝ))
        (volume : Measure (RealVector k × RealVector d))
  have h₃ : MeasurePreserving
      (MeasurableEquiv.prodAssoc :
        (RealVector k × RealVector d) × (RealVector k × ℝ) ≃ᵐ
          RealVector k × (RealVector d × (RealVector k × ℝ))) volume volume :=
    volume_preserving_prodAssoc (α₁ := RealVector k) (β₁ := RealVector d)
      (γ₁ := RealVector k × ℝ)
  have h₄ : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (RealVector k))
        (aux_prismInnerReorderEquiv k d)) volume volume := by
    change MeasurePreserving
      (Prod.map (id : RealVector k → RealVector k) (aux_prismInnerReorderEquiv k d))
      volume volume
    simpa only [Measure.volume_eq_prod] using
      (MeasurePreserving.id (volume : Measure (RealVector k))).prod
        (aux_measurePreserving_prismInnerReorder k d)
  have h₅ : MeasurePreserving
      (MeasurableEquiv.prodAssoc.symm :
        RealVector k × (RealVector k × (ℝ × RealVector d)) ≃ᵐ
          (RealVector k × RealVector k) × (ℝ × RealVector d)) volume volume :=
    (volume_preserving_prodAssoc (α₁ := RealVector k) (β₁ := RealVector k)
      (γ₁ := ℝ × RealVector d)).symm
  change MeasurePreserving
    (MeasurableEquiv.prodAssoc.symm ∘
      ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl (RealVector k))
        (aux_prismInnerReorderEquiv k d)) ∘
        (MeasurableEquiv.prodAssoc ∘
          (MeasurableEquiv.prodComm ∘ MeasurableEquiv.prodAssoc.symm))) ) volume volume
  exact h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))
end Auto
