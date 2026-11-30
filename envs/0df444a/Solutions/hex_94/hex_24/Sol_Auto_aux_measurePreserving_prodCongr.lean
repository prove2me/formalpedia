-- Prove2me | solution 1 for Auto.aux_measurePreserving_prodCongr
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:42:49.936049+00:00
-- url     : https://prove2.me/submissions/dff682de-b555-4772-899e-1392063deb20

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels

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
    {A B C D : Type*} [MeasureSpace A] [MeasureSpace B]
    [MeasureSpace C] [MeasureSpace D]
    [SFinite (volume : Measure A)] [SFinite (volume : Measure B)]
    [SFinite (volume : Measure C)] [SFinite (volume : Measure D)]
    (e₁ : A ≃ᵐ B) (e₂ : C ≃ᵐ D)
    (h₁ : MeasurePreserving e₁ volume volume)
    (h₂ : MeasurePreserving e₂ volume volume) :
    MeasurePreserving (MeasurableEquiv.prodCongr e₁ e₂) volume volume := by
  change MeasurePreserving (Prod.map e₁ e₂) volume volume
  simpa only [Measure.volume_eq_prod] using h₁.prod h₂
end Auto
