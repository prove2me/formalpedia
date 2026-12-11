-- Prove2me | solution 1 for GeneralRelativity.geometricTemperature_reduction
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-11T22:41:03.08933+00:00
-- url     : https://prove2.me/submissions/d620bcff-796e-4a0d-b8d6-4db41eae4573

import Mathlib
import Definitions.hex_d7.hex_d0.Def_GeometricTemperature

open GeneralRelativity in
theorem _root_.solution (M rho c Estar : Real) :
    geometricTemperatureGlobal M c Estar = M * c ^ 2 / Estar ∧
    geometricTemperatureLocal rho c Estar = rho * c ^ 2 / Estar := by
  constructor
  · rfl
  · rfl
