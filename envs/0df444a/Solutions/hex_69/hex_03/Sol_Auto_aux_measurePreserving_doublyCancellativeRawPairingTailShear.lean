-- Prove2me | solution 1 for Auto.aux_measurePreserving_doublyCancellativeRawPairingTailShear
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:18:17.472737+00:00
-- url     : https://prove2.me/submissions/7379078f-261f-4a6d-bc14-b8445cce2847

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_0d.hex_c6.Thm_Auto_aux_measurePreserving_doublyCancellativeRawPairingTailScalarEquiv
public import Theorems.hex_8a.hex_68.Thm_Auto_aux_measurePreserving_doublyCancellativeRawPairingScalarShear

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
    (k : ℕ) :
    MeasurePreserving (aux_doublyCancellativeRawPairingTailShear k)
      volume volume := by
  have hleft : MeasurePreserving
      ((aux_doublyCancellativeRawPairingTailScalarEquiv k).prodCongr
        (MeasurableEquiv.refl ℝ)) volume volume := by
    change MeasurePreserving
      (Prod.map (aux_doublyCancellativeRawPairingTailScalarEquiv k)
        (id : ℝ → ℝ)) volume volume
    simpa only [Measure.volume_eq_prod, id_eq] using
      (aux_measurePreserving_doublyCancellativeRawPairingTailScalarEquiv k).prod
        (MeasurePreserving.id (volume : Measure ℝ))
  have hright : MeasurePreserving
      ((aux_doublyCancellativeRawPairingTailScalarEquiv k).symm.prodCongr
        (MeasurableEquiv.refl ℝ)) volume volume := by
    change MeasurePreserving
      (Prod.map (aux_doublyCancellativeRawPairingTailScalarEquiv k).symm
        (id : ℝ → ℝ)) volume volume
    simpa only [Measure.volume_eq_prod, id_eq] using
      ((aux_measurePreserving_doublyCancellativeRawPairingTailScalarEquiv k).symm
        (aux_doublyCancellativeRawPairingTailScalarEquiv k)).prod
          (MeasurePreserving.id (volume : Measure ℝ))
  exact hright.comp
    (aux_measurePreserving_doublyCancellativeRawPairingScalarShear.comp hleft)
end Auto
