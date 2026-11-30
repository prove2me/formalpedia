-- Prove2me | solution 1 for Auto.aux_doublyCancellativeTailEquiv_symm_const
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:11:04.328858+00:00
-- url     : https://prove2.me/submissions/81fbdf65-dc65-43a3-922d-dc1cd66ee4f2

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
theorem _root_.solution (k : ℕ) (t : ℝ) :
    (aux_doublyCancellativeTailEquiv k).symm (fun _ : Fin 1 => t) =
      (fun _ : Fin (k + 1 + 1 - (k + 1)) => t) := by
  funext i
  change (Equiv.piCongrLeft (fun _ : Fin 1 => ℝ)
    (finCongr (Nat.add_sub_cancel_left (k + 1) 1))).symm (fun _ => t) i = t
  rw [Equiv.piCongrLeft_symm_apply]
end Auto
