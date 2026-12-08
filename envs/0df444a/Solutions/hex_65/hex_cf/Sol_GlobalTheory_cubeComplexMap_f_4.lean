-- Prove2me | solution 4 for GlobalTheory.cubeComplexMap_f
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:39:20.705717+00:00
-- url     : https://prove2.me/submissions/cea35a22-4ac4-44dd-89f8-029d6a27cead

import Mathlib
import Definitions.hex_59.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsIsoTermComparisonRestrictScalars
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits
universe v v' u u'
open GlobalTheory
variable {ι : Type} [LinearOrder ι] {R : Type u} [Ring R]
theorem solution {A B : Cube.{v} ι R} (φ : A ⟶ B) (p : ℕ) :
    (cubeComplexMap φ).f p = ModuleCat.ofHom (Cube.termMap φ p) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold cubeComplexMap; try unfold ModuleCat.ofHom; try unfold Cube.termMap; first | rfl | omega | ring | norm_num | simp_all | grind)
