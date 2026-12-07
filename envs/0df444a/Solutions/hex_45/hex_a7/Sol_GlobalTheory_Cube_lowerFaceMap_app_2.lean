-- Prove2me | solution 2 for GlobalTheory.Cube.lowerFaceMap_app
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:09:16.998787+00:00
-- url     : https://prove2.me/submissions/fbb6a52a-be8f-4515-a658-4b1ad95b2c4e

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
theorem solution {A B : Cube.{v} ι R} (φ : A ⟶ B) (s : Finset κ) :
    (lowerFaceMap e φ).app s = φ.app (s.map e.toEmbedding) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
