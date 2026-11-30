-- Prove2me | solution 1 for Auto.aux_measurePreserving_a2AffineMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:06:51.826275+00:00
-- url     : https://prove2.me/submissions/ba639a52-c67c-481c-91f3-0d3c81363baa

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_c9.hex_29.Thm_Auto_aux_volume_preserving_prod_swap
public import Theorems.hex_6e.hex_18.Thm_Auto_aux_measurePreserving_scalarAffine

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (d : ℕ) :
    MeasurePreserving
      (fun p : ℝ × RealVector (d + 1) => (p.2, p.2 0 - p.1)) volume volume := by
  have haff : MeasurePreserving
      (fun p : ℝ × RealVector (d + 1) => (p.2 0 - p.1, p.2)) volume volume :=
    aux_measurePreserving_scalarAffine (d + 1) (fun x => x 0)
      (continuous_apply (A := fun _ : Fin (d + 1) => ℝ) 0)
  have hswap : MeasurePreserving
      (Prod.swap : ℝ × RealVector (d + 1) → RealVector (d + 1) × ℝ) volume volume := by
    simpa only [Measure.volume_eq_prod] using
      (aux_volume_preserving_prod_swap (volume : Measure ℝ)
        (volume : Measure (RealVector (d + 1))))
  convert hswap.comp haff using 1
  rfl
end Auto
