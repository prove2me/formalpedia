-- Prove2me | solution 3 for GroundTheory.Automorphic.GodementJacquet.mem_lieLevi
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:43:22.096579+00:00
-- url     : https://prove2.me/submissions/272a7991-345d-45e7-a905-0e1a8c3ac711

import Mathlib
import Definitions.hex_89.hex_79.Def_GroundTheory_AutomorphicForms_GL2_GJZetaDefs
import Definitions.hex_92.hex_2e.Def_GroundTheory_AutomorphicForms_Measures
import Definitions.hex_35.hex_e9.Def_GroundTheory_AutomorphicForms_GL2_GJParabolicFubini
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Iwasawa Measures MeasureTheory Measure Topology Set
open scoped NNReal ENNReal
set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α]
variable (F n) (β : Fin n → α)
variable {F n β}
theorem solution {A : Matrix (Fin n) (Fin n) F} :
    A ∈ lieLevi F n β ↔ ∀ i j, β i ≠ β j → A i j = 0 := by
  try intros
  first | exact Iff.rfl | tauto | simp | simp_all | (constructor <;> intro h <;> simp_all)
