-- Prove2me | solution 1 for FD1D.V5.spatialSelectedLabel_demand_measurable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:48:10.030169+00:00
-- url     : https://prove2.me/submissions/01c7d772-e88d-45dd-9409-0000a56d81a9

import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Definitions.hex_c3.hex_e0.Def_FD1D_V5_ContinuousState
import Theorems.hex_84.hex_09.Thm_FD1D_V5_spatialSelectedLabel_measurable

set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory
open FD1D.V5
namespace FD1D.V5
theorem _root_.solution
    (L : ℕ) (a : ℝ) (fallback : Fin m) (s : SpatialState m) :
    Measurable (fun u : unitInterval =>
      spatialSelectedLabel L a fallback s u) :=
  (spatialSelectedLabel_measurable L a fallback).comp
    (measurable_const.prodMk measurable_id)
end FD1D.V5
