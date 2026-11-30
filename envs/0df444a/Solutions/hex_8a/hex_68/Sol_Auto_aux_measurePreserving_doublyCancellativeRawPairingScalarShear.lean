-- Prove2me | solution 1 for Auto.aux_measurePreserving_doublyCancellativeRawPairingScalarShear
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:11:25.518752+00:00
-- url     : https://prove2.me/submissions/f2d74f08-4808-4925-9a3d-e276fbde62cc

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
theorem _root_.solution :
    MeasurePreserving aux_doublyCancellativeRawPairingScalarShear volume volume := by
  have h1 : MeasurePreserving
      (fun p : ℝ × ℝ => (p.2, -p.2 + p.1)) volume volume := by
    simpa only [Measure.volume_eq_prod] using
      (measurePreserving_prod_neg_add_swap (volume : Measure ℝ) (volume : Measure ℝ))
  have h2 : MeasurePreserving
      (fun p : ℝ × ℝ => (p.2, p.2 + p.1)) volume volume := by
    simpa only [Measure.volume_eq_prod] using
      (measurePreserving_prod_add_swap (volume : Measure ℝ) (volume : Measure ℝ))
  convert h2.comp h1 using 1
  funext p
  rcases p with ⟨x, q⟩
  simp [aux_doublyCancellativeRawPairingScalarShear, Function.comp_apply]
  ring
end Auto
