-- Prove2me | solution 1 for Auto.aux_prismCoordinates_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:23:20.505702+00:00
-- url     : https://prove2.me/submissions/050e9c63-b773-486d-9641-4a1573d2ec10

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_fe.hex_82.Thm_Auto_aux_concatVectorEquiv_apply

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n k : ℕ) (hkn : k ≤ n) (u a : RealVector k)
    (s : ℝ) (t : RealVector (n - k)) :
    aux_prismCoordinates n k hkn (u, (s, concatVector n k hkn a t)) =
      ((a, a + u), aux_prismFiber s a t) := by
  rw [← aux_concatVectorEquiv_apply n k hkn a t]
  simp [aux_prismCoordinates]
end Auto
