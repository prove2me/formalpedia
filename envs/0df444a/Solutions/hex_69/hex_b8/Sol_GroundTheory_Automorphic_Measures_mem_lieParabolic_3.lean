-- Prove2me | solution 3 for GroundTheory.Automorphic.Measures.mem_lieParabolic
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:56:50.305926+00:00
-- url     : https://prove2.me/submissions/3c7b1e6a-7984-40a9-9ddc-f21e5f8551af

import Mathlib
import Definitions.hex_7d.hex_11.Def_GroundTheory_AutomorphicForms_MeasuresGL
import Definitions.hex_5e.hex_ed.Def_GroundTheory_AutomorphicForms_Iwasawa
import Definitions.hex_74.hex_4a.Def_GroundTheory_AutomorphicForms_MeasuresParabolic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open MeasureTheory Measure Topology Filter Set ValuativeRel Iwasawa
open scoped NNReal ENNReal Pointwise
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.Measures
variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (n : ℕ) {α : Type*} [LinearOrder α] (β : Fin n → α)
theorem solution {A : Matrix (Fin n) (Fin n) F} :
    A ∈ lieParabolic F n β ↔ A.BlockTriangular β := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold lieParabolic; try unfold A.BlockTriangular; first | tauto | simp_all | grind | aesop)
