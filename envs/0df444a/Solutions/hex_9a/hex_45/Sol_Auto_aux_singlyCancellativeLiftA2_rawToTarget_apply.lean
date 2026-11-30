-- Prove2me | solution 1 for Auto.aux_singlyCancellativeLiftA2_rawToTarget_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:10:17.828133+00:00
-- url     : https://prove2.me/submissions/2b9fdf23-10fa-45b4-9622-7f960ca564f7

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
theorem _root_.solution (k d : ℕ)
    (u : RealVector (k + 1)) (s q : ℝ) (z : RealVector (k + 1 + d)) :
    aux_singlyCancellativeLiftA2_rawToTarget k d (((u, s), q), z) =
      let c := aux_prismCoordinates (k + 1 + d) (k + 1) (by omega) (u, (s, z))
      ((c.1, q), (aux_singlyCancellativeLiftA2_newPrismTailEquiv k d).symm c.2) := by
  rfl
end Auto
