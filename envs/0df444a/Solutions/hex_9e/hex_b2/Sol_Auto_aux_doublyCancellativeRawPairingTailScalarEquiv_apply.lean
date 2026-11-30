-- Prove2me | solution 1 for Auto.aux_doublyCancellativeRawPairingTailScalarEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:18:15.342218+00:00
-- url     : https://prove2.me/submissions/a0aa7f07-6a04-416f-b66d-98a3891517ec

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
    (x : RealVector (k + 1 + 1 - (k + 1))) :
    aux_doublyCancellativeRawPairingTailScalarEquiv k x = x ⟨0, by omega⟩ := by
  let : Unique (Fin (k + 1 + 1 - (k + 1))) := by
    have hd : k + 1 + 1 - (k + 1) = 1 := by omega
    simpa only [hd] using (inferInstance : Unique (Fin 1))
  let i0 : Fin (k + 1 + 1 - (k + 1)) := ⟨0, by omega⟩
  change x default = x i0
  exact congrArg x (Subsingleton.elim _ _)
end Auto
