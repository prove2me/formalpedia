-- Prove2me | solution 1 for Auto.aux_integral_topFiber
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:18:38.501738+00:00
-- url     : https://prove2.me/submissions/937477bb-1521-4698-bcd7-72d36a619a82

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
theorem _root_.solution (n : ℕ) (f : ℝ → ℝ) :
    (∫ x : RealVector (n - n + 1), f (x (aux_topFiberIndex n))) = ∫ q : ℝ, f q := by
  let : Unique (Fin (n - n + 1)) :=
    { default := aux_topFiberIndex n
      uniq := fun i => Fin.ext (by omega) }
  let e := MeasurableEquiv.piUnique (fun _ : Fin (n - n + 1) => ℝ)
  have he : MeasurePreserving e volume volume :=
    volume_preserving_piUnique (fun _ : Fin (n - n + 1) => ℝ)
  have hcoordinate (x : RealVector (n - n + 1)) : e x = x (aux_topFiberIndex n) := by
    change x default = x (aux_topFiberIndex n)
    congr 1
  calc
    (∫ x : RealVector (n - n + 1), f (x (aux_topFiberIndex n))) =
        ∫ x : RealVector (n - n + 1), f (e x) := by
          apply integral_congr_ae
          filter_upwards [] with x
          rw [hcoordinate]
    _ = ∫ q : ℝ, f q := he.integral_comp' f
end Auto
