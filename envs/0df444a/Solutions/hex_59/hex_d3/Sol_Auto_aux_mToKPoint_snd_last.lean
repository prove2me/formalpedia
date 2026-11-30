-- Prove2me | solution 1 for Auto.aux_mToKPoint_snd_last
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:48:41.541677+00:00
-- url     : https://prove2.me/submissions/d5b65c45-e9cb-4440-90dc-5e4ee612d106

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (d : ℕ) (z : RealVector (d + 1) × ℝ)
    (p : RealVector d) :
    (mToKPoint (d + 1) (by omega) z p).2 (Fin.last d) =
      z.2 - coordinateSum p := by
  have hlast : lastIndex (d + 1) (by omega) = Fin.last d := Fin.ext rfl
  simp [mToKPoint, hlast]
end Auto
