-- Prove2me | solution 1 for Auto.aux_measurePreserving_doublyCancellativeRawPairingShear
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:25:54.453494+00:00
-- url     : https://prove2.me/submissions/adf1232d-9bdb-4aaa-88b3-1673e541afc5

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_69.hex_03.Thm_Auto_aux_measurePreserving_doublyCancellativeRawPairingTailShear

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k : ℕ) :
    MeasurePreserving (aux_doublyCancellativeRawPairingShear k) volume volume := by
  let Y := RealVector (k + 1) × RealVector (k + 1)
  let X := RealVector (k + 1 + 1 - (k + 1))
  let inner : (ℝ × X) × ℝ ≃ᵐ (ℝ × X) × ℝ :=
    (MeasurableEquiv.prodAssoc : (ℝ × X) × ℝ ≃ᵐ ℝ × (X × ℝ)).trans
      (((MeasurableEquiv.refl ℝ).prodCongr
        (aux_doublyCancellativeRawPairingTailShear k)).trans
          (MeasurableEquiv.prodAssoc.symm :
            ℝ × (X × ℝ) ≃ᵐ (ℝ × X) × ℝ))
  have h1 : MeasurePreserving
      (MeasurableEquiv.prodAssoc : (ℝ × X) × ℝ ≃ᵐ ℝ × (X × ℝ)) volume volume :=
    volume_preserving_prodAssoc
  have h2 : MeasurePreserving
      ((MeasurableEquiv.refl ℝ).prodCongr
        (aux_doublyCancellativeRawPairingTailShear k)) volume volume := by
    change MeasurePreserving
      (Prod.map (id : ℝ → ℝ) (aux_doublyCancellativeRawPairingTailShear k))
        volume volume
    simpa only [Measure.volume_eq_prod, id_eq] using
      (MeasurePreserving.id (volume : Measure ℝ)).prod
        (aux_measurePreserving_doublyCancellativeRawPairingTailShear k)
  have h3 : MeasurePreserving
      (MeasurableEquiv.prodAssoc.symm :
        ℝ × (X × ℝ) ≃ᵐ (ℝ × X) × ℝ) volume volume :=
    volume_preserving_prodAssoc.symm
  have hInner : MeasurePreserving inner volume volume := h3.comp (h2.comp h1)
  have h4 : MeasurePreserving
      (MeasurableEquiv.prodAssoc :
        (Y × (ℝ × X)) × ℝ ≃ᵐ Y × ((ℝ × X) × ℝ)) volume volume :=
    volume_preserving_prodAssoc
  have h5 : MeasurePreserving
      ((MeasurableEquiv.refl Y).prodCongr inner) volume volume := by
    change MeasurePreserving (Prod.map (id : Y → Y) inner) volume volume
    simpa only [Measure.volume_eq_prod, id_eq] using
      (MeasurePreserving.id (volume : Measure Y)).prod hInner
  have h6 : MeasurePreserving
      (MeasurableEquiv.prodAssoc.symm :
        Y × ((ℝ × X) × ℝ) ≃ᵐ (Y × (ℝ × X)) × ℝ) volume volume :=
    volume_preserving_prodAssoc.symm
  change MeasurePreserving
    ((MeasurableEquiv.prodAssoc.trans
      (((MeasurableEquiv.refl Y).prodCongr inner).trans
        MeasurableEquiv.prodAssoc.symm) :
      (Y × (ℝ × X)) × ℝ ≃ᵐ (Y × (ℝ × X)) × ℝ)) volume volume
  exact h6.comp (h5.comp h4)
end Auto
