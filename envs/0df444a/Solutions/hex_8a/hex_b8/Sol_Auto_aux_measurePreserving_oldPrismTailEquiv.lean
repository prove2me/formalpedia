-- Prove2me | solution 1 for Auto.aux_measurePreserving_oldPrismTailEquiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:09:32.821732+00:00
-- url     : https://prove2.me/submissions/08f56e1b-a988-4df0-bc38-15bb8209a969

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
theorem _root_.solution (k d : ℕ) :
    MeasurePreserving (aux_oldPrismTailEquiv k d) volume volume := by
  exact volume_measurePreserving_piCongrLeft (fun _ : Fin (k + 1 + d - k) => ℝ)
    (finCongr (by omega))
end Auto
