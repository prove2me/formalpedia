-- Prove2me | solution 1 for FD1D.V5.spatialLeaves_measurable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:52:11.591675+00:00
-- url     : https://prove2.me/submissions/321cd2a1-233c-41e1-bbe2-23a9c1157de9

import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Definitions.hex_c3.hex_e0.Def_FD1D_V5_ContinuousState
import Theorems.hex_56.hex_c5.Thm_FD1D_V5_spatialLeaf_measurable

set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory
open FD1D.V5
namespace FD1D.V5
theorem _root_.solution (L : ℕ) :
    Measurable (spatialLeaves L : SpatialState m → Fin m → DyadicNode L) := by
  rw [measurable_pi_iff]
  exact spatialLeaf_measurable L
end FD1D.V5
