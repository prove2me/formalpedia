-- Prove2me | solution 1 for VpVnpSeparationCore.clifford_generators_relations
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T07:35:13.455029+00:00
-- url     : https://prove2.me/submissions/cf78da73-1860-48c1-ad97-573930a2ca32

import Definitions.hex_1b.hex_11.Def_VpVnpSeparationCore_91RAWQ

open VpVnpSeparationCore

theorem solution :
    mat2Mul pauliX pauliX = I2 ∧
    mat2Mul pauliZ pauliZ = I2 ∧
    mat2Mul pauliX pauliZ = mat2Neg (mat2Mul pauliZ pauliX) := by
  refine ⟨rfl, rfl, rfl⟩
