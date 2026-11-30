-- Prove2me | solution 1 for Auto.aux_measurePreserving_doublyCancellativeCSPairingSwap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:18:27.861969+00:00
-- url     : https://prove2.me/submissions/5ff0540f-afa6-4886-973f-157e19fc3808

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_08.hex_9a.Thm_Auto_aux_measurePreserving_doublyCancellativeCSPairingScalarSwap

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
    MeasurePreserving (aux_doublyCancellativeCSPairingSwap k) volume volume := by
  let e := aux_doublyCancellativePairEquiv k
  have htail : MeasurePreserving (aux_doublyCancellativeTailEquiv k) volume volume := by
    simpa [aux_doublyCancellativeTailEquiv] using
      (volume_measurePreserving_piCongrLeft (fun _ : Fin 1 => ℝ)
        (finCongr (Nat.add_sub_cancel_left (k + 1) 1)))
  have htailProd : MeasurePreserving
      (Prod.map (id : ℝ → ℝ) (aux_doublyCancellativeTailEquiv k)) volume volume := by
    simpa only [Measure.volume_eq_prod, id_eq] using
      (MeasurePreserving.id (volume : Measure ℝ)).prod htail
  let Y := RealVector (k + 1) × RealVector (k + 1)
  have he : MeasurePreserving e volume volume := by
    have hfun : (e : aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1) →
        ((RealVector (k + 1) × RealVector (k + 1)) × (ℝ × RealVector 1))) =
        Prod.map (id : Y → Y) (Prod.map (id : ℝ → ℝ)
          (aux_doublyCancellativeTailEquiv k)) := by
      funext p
      rfl
    rw [hfun]
    exact (MeasurePreserving.id (volume : Measure Y)).prod htailProd
  have hs : MeasurePreserving (aux_doublyCancellativeCSPairingScalarSwap k)
      volume volume := aux_measurePreserving_doublyCancellativeCSPairingScalarSwap k
  have hcomp : MeasurePreserving
      ((e.symm : ((RealVector (k + 1) × RealVector (k + 1)) × (ℝ × RealVector 1)) →
        aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1)) ∘
        aux_doublyCancellativeCSPairingScalarSwap k ∘ e) volume volume :=
    (he.symm e).comp (hs.comp he)
  change MeasurePreserving (fun p => e.symm
    (aux_doublyCancellativeCSPairingScalarSwap k (e p))) volume volume
  exact hcomp
end Auto
