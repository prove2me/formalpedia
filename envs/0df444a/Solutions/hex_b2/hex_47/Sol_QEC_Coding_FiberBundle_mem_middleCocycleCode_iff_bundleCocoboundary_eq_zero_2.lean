-- Prove2me | solution 2 for QEC.Coding.FiberBundle.mem_middleCocycleCode_iff_bundleCocoboundary_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:42.070908+00:00
-- url     : https://prove2.me/submissions/af949b5d-1496-4c92-b519-bcb9e970cdef

import Mathlib
import Definitions.hex_f5.hex_14.Def_QEC_Coding_FiberBundle_CohomologyDistance
import Definitions.hex_19.hex_6a.Def_QEC_Coding_FiberBundle_CohomologyRepresentatives
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.FiberBundle
universe u
theorem solution
    {baseZero baseOne fiberZero fiberOne : Type u}
    [Fintype baseZero] [DecidableEq baseZero]
    [Fintype baseOne] [DecidableEq baseOne]
    [Fintype fiberZero] [DecidableEq fiberZero]
    [Fintype fiberOne] [DecidableEq fiberOne]
    (D : Data baseZero baseOne fiberZero fiberOne)
    (z : Word (ZMod 2)
      (QubitIndex baseZero baseOne fiberZero fiberOne)) :
    z ∈ (chainComplex D).middleCocycleCode.carrier ↔
      bundleCocoboundary D z = 0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold chainComplex; try unfold middleCocycleCode.carrier; try unfold bundleCocoboundary; first | rfl | simp_all | ring | omega | grind | aesop)
