-- Prove2me | solution 1 for Auto.aux_doublyCancellativeCSRawR_swap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:42:51.453452+00:00
-- url     : https://prove2.me/submissions/ebb0d9d2-7bea-4c6d-9786-dd864d074527

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_f0.hex_39.Thm_Auto_aux_doublyCancellativeCSPairingSwap_apply
public import Theorems.hex_08.hex_22.Thm_Auto_aux_coordinateSum_doublyCancellativeConstTail

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k : ℕ) (rho : KKernel (k + 1))
    (p : aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1)) :
    aux_singlyCancellativeCSRawR (k + 1 + 1) (k + 1) rho
      (aux_doublyCancellativeCSPairingSwap k p) =
      aux_singlyCancellativeCSRawR (k + 1 + 1) (k + 1) rho p := by
  rcases p with ⟨y, t, z⟩
  rw [aux_doublyCancellativeCSPairingSwap_apply]
  unfold aux_singlyCancellativeCSRawR
  rw [aux_coordinateSum_doublyCancellativeConstTail]
  congr 1
  change (y.2 - y.1, coordinateSum y.1 + coordinateSum z + t) =
    (y.2 - y.1, coordinateSum y.1 + t + coordinateSum z)
  congr 1
  ring
end Auto
