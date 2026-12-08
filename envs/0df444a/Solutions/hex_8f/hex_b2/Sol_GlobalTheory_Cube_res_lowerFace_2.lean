-- Prove2me | solution 2 for GlobalTheory.Cube.res_lowerFace
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:49:22.8582+00:00
-- url     : https://prove2.me/submissions/de10f8f7-5a24-42a1-9ded-827cb160db59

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
theorem solution (A : Cube.{v} ι R) {s t : Finset κ} (h : s ⊆ t) :
    res (lowerFace e A) h = res A (Finset.map_subset_map.2 h) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
