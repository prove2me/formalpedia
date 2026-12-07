-- Prove2me | solution 2 for GlobalTheory.Cube.lowerFace_obj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:49:01.569628+00:00
-- url     : https://prove2.me/submissions/9c2fa121-a5dc-49fc-965e-f3f135d5fb54

import Mathlib
import Definitions.hex_59.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsIsoTermComparisonRestrictScalars
import Definitions.hex_da.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CubeComplexAcyclicIffQuasiIsoCechAug
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits HomologicalComplex
universe v u
open GlobalTheory
open GlobalTheory.Cube
variable {ι κ : Type} [LinearOrder ι] [LinearOrder κ] {R : Type u} [Ring R]
variable (e : κ ↪o ι) (i : ι)
theorem solution (A : Cube.{v} ι R) (s : Finset κ) :
    (lowerFace e A).obj s = A.obj (s.map e.toEmbedding) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
