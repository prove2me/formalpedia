-- Prove2me | solution 2 for GlobalTheory.Cube.suppMap_app
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:40:49.106223+00:00
-- url     : https://prove2.me/submissions/c5c17c2f-edad-4409-b54f-aca394baf528

import Mathlib
import Definitions.hex_da.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CubeComplexAcyclicIffQuasiIsoCechAug
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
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
variable {ι : Type} {R : Type u} [Ring R]
variable {A B : Cube.{v} ι R} {P P' : Set (Finset ι)} {hP : P.OrdConnected}
  {hP' : P'.OrdConnected}
theorem solution (φ : A ⟶ B) (h) (s : Finset ι) :
    ((suppMap φ hP hP' h).app s).hom = suppMapApp φ hP hP' s := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
