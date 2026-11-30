-- Prove2me | solution 1 for FD1D.V5.spatialStep_noise_measurable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:55:56.95446+00:00
-- url     : https://prove2.me/submissions/d0c80342-6a12-43a1-9fd7-27374e218353

import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Definitions.hex_c3.hex_e0.Def_FD1D_V5_ContinuousState
import Theorems.hex_c8.hex_b4.Thm_FD1D_V5_spatialStep_measurable

set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory
open FD1D.V5
namespace FD1D.V5
theorem _root_.solution
    (L : ℕ) (a : ℝ) (fallback : Fin m) (s : SpatialState m) :
    Measurable (spatialStep L a fallback s) :=
  (spatialStep_measurable L a fallback).comp
    (measurable_const.prodMk measurable_id)
end FD1D.V5
