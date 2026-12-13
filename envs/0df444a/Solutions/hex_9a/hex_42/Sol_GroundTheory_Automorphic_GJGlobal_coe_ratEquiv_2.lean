-- Prove2me | solution 2 for GroundTheory.Automorphic.GJGlobal.coe_ratEquiv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:58:23.535472+00:00
-- url     : https://prove2.me/submissions/1277aee8-1cdd-4ba0-907a-1c000e97a1bf

import Mathlib
import Definitions.hex_6f.hex_23.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalHaar
import Definitions.hex_e3.hex_82.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalMellin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Set ComplexConjugate
open scoped NumberField.AdeleRing ENNReal NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open Reduction RightCosetSpace GroundTheory.Global
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
theorem solution (γ : GL (Fin n) K) :
    ((ratEquiv γ : rationalGLOne K n) : normOneGL K n) = ratElt γ := by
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
  | (try unfold normOneGL; try unfold ratElt; first | rfl | simp_all | ring | omega | grind | aesop)
