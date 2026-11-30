-- Prove2me | solution 1 for Auto.aux_measurePreserving_singlyCancellativeB2Reorder
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:39:16.248236+00:00
-- url     : https://prove2.me/submissions/522b1396-6fc6-4087-87a5-97094ea62db7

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
theorem _root_.solution (k d : ℕ) :
    MeasurePreserving (aux_singlyCancellativeB2Reorder k d) volume volume := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (RealVector k × RealVector k))
        (MeasurableEquiv.prodComm : ℝ × RealVector d ≃ᵐ RealVector d × ℝ)) volume volume := by
    change MeasurePreserving
      (Prod.map (id : RealVector k × RealVector k → RealVector k × RealVector k)
        (Prod.swap : ℝ × RealVector d → RealVector d × ℝ)) volume volume
    simpa only [Measure.volume_eq_prod] using
      (MeasurePreserving.id (volume : Measure (RealVector k × RealVector k))).prod
        (aux_volume_preserving_prod_swap (volume : Measure ℝ)
          (volume : Measure (RealVector d)))
  have h2 : MeasurePreserving
      (MeasurableEquiv.prodAssoc.symm :
        (RealVector k × RealVector k) × (RealVector d × ℝ) ≃ᵐ
          ((RealVector k × RealVector k) × RealVector d) × ℝ) volume volume :=
    (volume_preserving_prodAssoc (α₁ := RealVector k × RealVector k) (β₁ := RealVector d)
      (γ₁ := ℝ)).symm
  change MeasurePreserving
      (MeasurableEquiv.prodAssoc.symm ∘
        MeasurableEquiv.prodCongr (MeasurableEquiv.refl (RealVector k × RealVector k))
          (MeasurableEquiv.prodComm : ℝ × RealVector d ≃ᵐ RealVector d × ℝ)) volume volume
  exact h2.comp h1
end Auto
