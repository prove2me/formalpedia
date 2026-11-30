-- Prove2me | solution 1 for Auto.aux_oldPrismTailEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:09:25.873675+00:00
-- url     : https://prove2.me/submissions/97eda40b-9456-4247-833c-0e2a1968aeec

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
theorem _root_.solution (k d : ℕ) (x : RealVector (d + 1)) :
    aux_oldPrismTailEquiv k d x = aux_oldPrismTail k d x := by
  funext i
  let e : Fin (d + 1) ≃ Fin (k + 1 + d - k) := finCongr (by omega)
  change MeasurableEquiv.piCongrLeft (fun _ : Fin (k + 1 + d - k) => ℝ) e x i = _
  rw [← e.apply_symm_apply i]
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  unfold aux_oldPrismTail
  congr 1
end Auto
