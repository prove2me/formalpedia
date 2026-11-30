-- Prove2me | solution 1 for FD1D.V5.spatialLeaf_measurable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:45:51.524051+00:00
-- url     : https://prove2.me/submissions/9cad62ea-844a-403d-8cc1-1b01de9a681c

import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Definitions.hex_c3.hex_e0.Def_FD1D_V5_ContinuousState
import Theorems.hex_27.hex_f3.Thm_FD1D_V5_spatialCoordinate_measurable

set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory
open FD1D.V5
namespace FD1D.V5
theorem _root_.solution (L : ℕ) (j : Fin m) :
    Measurable (fun s : SpatialState m => spatialLeaves L s j) := by
  exact (DyadicMass.uniformArrivalMass L).selectedIndex_measurable.comp
    (spatialCoordinate_measurable j)
end FD1D.V5
