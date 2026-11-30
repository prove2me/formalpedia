-- Prove2me | solution 1 for Auto.aux_singlyCancellativeLiftShear_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:42:17.888256+00:00
-- url     : https://prove2.me/submissions/2813d299-49ca-41d9-8eb9-77874902b6ae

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
theorem _root_.solution (k : ℕ)
    (u : RealVector (k + 1) × ℝ) (q : ℝ) :
    aux_singlyCancellativeLiftShear k (u, q) =
      (((fun i => u.1 i.castSucc, u.2 - q), u.1 (Fin.last k) + q), q) := by
  simp [aux_singlyCancellativeLiftShear, aux_lastCoordinateSplit,
    aux_singlyCancellativeLiftScalarShear]
end Auto
