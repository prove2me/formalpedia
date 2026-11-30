-- Prove2me | solution 1 for FD1D.V5.toConfiguration_leaf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:28:20.425064+00:00
-- url     : https://prove2.me/submissions/15370051-537b-44d3-9a0b-876cf4785b86

import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Definitions.hex_c3.hex_e0.Def_FD1D_V5_ContinuousState

set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory
open FD1D.V5
namespace FD1D.V5
theorem _root_.solution (L : ℕ) (s : SpatialState m) (j : Fin m) :
    (toConfiguration L s).leaf j = spatialLeaves L s j :=
  rfl
end FD1D.V5
