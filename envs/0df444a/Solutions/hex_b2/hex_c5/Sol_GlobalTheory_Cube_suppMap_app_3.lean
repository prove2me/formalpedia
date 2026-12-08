-- Prove2me | solution 3 for GlobalTheory.Cube.suppMap_app
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:36:10.506484+00:00
-- url     : https://prove2.me/submissions/8db8cf6b-7b8d-45a7-979e-a9be6aa21c31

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold suppMap; try unfold app; try unfold suppMapApp; first | rfl | ring | abel | norm_num | simp_all | grind)
