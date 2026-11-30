-- Prove2me | solution 1 for Auto.aux_measurePreserving_doublyCancellativeCSGlobalReorder
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:10:22.385661+00:00
-- url     : https://prove2.me/submissions/3ae06edf-bf0d-4aeb-94dd-b54765f51477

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
theorem _root_.solution
    (n k : ℕ) :
    MeasurePreserving (aux_doublyCancellativeCSGlobalReorder n k) volume volume := by
  let A := (RealVector k × ℝ) × ℝ
  have h1 : MeasurePreserving (MeasurableEquiv.prodAssoc :
      (A × ℝ) × RealVector n ≃ᵐ A × (ℝ × RealVector n)) volume volume :=
    volume_preserving_prodAssoc
  have h2 : MeasurePreserving
      ((MeasurableEquiv.refl A).prodCongr
        (MeasurableEquiv.prodComm : ℝ × RealVector n ≃ᵐ RealVector n × ℝ))
      volume volume := by
    change MeasurePreserving
      (Prod.map (id : A → A) (Prod.swap : ℝ × RealVector n → RealVector n × ℝ))
        volume volume
    simpa only [Measure.volume_eq_prod, id_eq] using
      (MeasurePreserving.id (volume : Measure A)).prod
        (aux_volume_preserving_prod_swap (volume : Measure ℝ)
          (volume : Measure (RealVector n)))
  have h3 : MeasurePreserving (MeasurableEquiv.prodAssoc.symm :
      A × (RealVector n × ℝ) ≃ᵐ (A × RealVector n) × ℝ) volume volume :=
    volume_preserving_prodAssoc.symm
  exact h3.comp (h2.comp h1)
end Auto
