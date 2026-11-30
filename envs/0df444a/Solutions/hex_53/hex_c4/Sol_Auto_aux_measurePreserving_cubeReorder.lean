-- Prove2me | solution 1 for Auto.aux_measurePreserving_cubeReorder
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:06:44.006186+00:00
-- url     : https://prove2.me/submissions/a08f7b67-bf64-424f-850e-060cbafabf49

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
theorem _root_.solution (d r : ℕ) :
    MeasurePreserving (aux_cubeReorderEquiv d r) volume volume := by
  have hassoc : MeasurePreserving
      (MeasurableEquiv.prodAssoc.symm :
        RealVector d × (RealVector d × RealVector r) ≃ᵐ
          (RealVector d × RealVector d) × RealVector r) volume volume :=
    (volume_preserving_prodAssoc (α₁ := RealVector d) (β₁ := RealVector d)
      (γ₁ := RealVector r)).symm
  have hswap : MeasurePreserving
      (MeasurableEquiv.prodCongr
        (MeasurableEquiv.prodComm : RealVector d × RealVector d ≃ᵐ
          RealVector d × RealVector d)
        (MeasurableEquiv.refl (RealVector r))) volume volume := by
    change MeasurePreserving
      (Prod.map (Prod.swap : RealVector d × RealVector d → RealVector d × RealVector d)
        (id : RealVector r → RealVector r)) volume volume
    simpa only [Measure.volume_eq_prod] using
      (aux_volume_preserving_prod_swap
        (volume : Measure (RealVector d)) (volume : Measure (RealVector d))).prod
        (MeasurePreserving.id (volume : Measure (RealVector r)))
  change MeasurePreserving
    ((MeasurableEquiv.prodCongr
      (MeasurableEquiv.prodComm : RealVector d × RealVector d ≃ᵐ
        RealVector d × RealVector d)
      (MeasurableEquiv.refl (RealVector r))) ∘ MeasurableEquiv.prodAssoc.symm)
      volume volume
  exact hswap.comp hassoc
end Auto
