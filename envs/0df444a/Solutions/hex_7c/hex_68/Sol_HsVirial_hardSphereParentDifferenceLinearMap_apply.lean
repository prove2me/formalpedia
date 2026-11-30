-- Prove2me | solution 1 for HsVirial.hardSphereParentDifferenceLinearMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:31:30.35713+00:00
-- url     : https://prove2.me/submissions/dcd44672-2a7a-492a-ac1d-79d2d8ac4354

import Definitions.hex_ad.hex_08.Def_HardSphereTree
import Definitions.hex_e2.hex_f4.Def_HardSphereGeometry
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference

set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (parent : ι → Option ι) (x : ι → ℝ) (i : ι) :
    hardSphereParentDifferenceLinearMap parent x i = match parent i with
      | none => x i
      | some p => x i - x p := by
  rfl
end HsVirial
