-- Prove2me | solution 1 for Auto.aux_measurePreserving_outerSquareReorder
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:50:46.848188+00:00
-- url     : https://prove2.me/submissions/3e347cd6-bf80-4c85-9de6-2117a00efd1d

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_c9.hex_29.Thm_Auto_aux_volume_preserving_prod_swap
public import Theorems.hex_94.hex_24.Thm_Auto_aux_measurePreserving_prodCongr

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution
    (Y R X T : Type*) [MeasureSpace Y] [MeasureSpace R]
    [MeasureSpace X] [MeasureSpace T]
    [SFinite (volume : Measure Y)] [SFinite (volume : Measure R)]
    [SFinite (volume : Measure X)] [SFinite (volume : Measure T)] :
    MeasurePreserving (aux_outerSquareReorder Y R X T) volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.prodAssoc :
      ((Y × R) × X) × T ≃ᵐ (Y × R) × (X × T)) volume volume :=
    volume_preserving_prodAssoc
  have h2 : MeasurePreserving (MeasurableEquiv.prodAssoc :
      (Y × R) × (X × T) ≃ᵐ Y × (R × (X × T))) volume volume :=
    volume_preserving_prodAssoc
  have h3 : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl Y)
        (MeasurableEquiv.prodComm : R × (X × T) ≃ᵐ (X × T) × R))
      volume volume := by
    apply aux_measurePreserving_prodCongr
    · exact MeasurePreserving.id volume
    · exact aux_volume_preserving_prod_swap (volume : Measure R)
        (volume : Measure (X × T))
  have h4 : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl Y)
        (MeasurableEquiv.prodCongr (MeasurableEquiv.prodComm : X × T ≃ᵐ T × X)
          (MeasurableEquiv.refl R))) volume volume := by
    apply aux_measurePreserving_prodCongr
    · exact MeasurePreserving.id volume
    · apply aux_measurePreserving_prodCongr
      · exact aux_volume_preserving_prod_swap (volume : Measure X) (volume : Measure T)
      · exact MeasurePreserving.id volume
  have h5 : MeasurePreserving (MeasurableEquiv.prodAssoc.symm :
      Y × ((T × X) × R) ≃ᵐ (Y × (T × X)) × R) volume volume :=
    volume_preserving_prodAssoc.symm
  convert h5.comp (h4.comp (h3.comp (h2.comp h1))) using 1
  funext p
  rfl
end Auto
