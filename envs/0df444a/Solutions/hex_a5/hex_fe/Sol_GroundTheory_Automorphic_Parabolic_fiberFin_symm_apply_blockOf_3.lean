-- Prove2me | solution 3 for GroundTheory.Automorphic.Parabolic.fiberFin_symm_apply_blockOf
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:12:13.128478+00:00
-- url     : https://prove2.me/submissions/a4eb6c95-75dd-42d0-96a0-f8f3d7b5938a

import Mathlib
import Definitions.hex_67.hex_a9.Def_GroundTheory_AutomorphicForms_LeviCartan
import Definitions.hex_f9.hex_82.Def_GroundTheory_AutomorphicForms_LeviStagesInduction
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal Topology
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α] (β : Fin n → α)
variable {β}
theorem solution (i : Fin n) :
    (fiberFin β (blockOf β i) ((fiberFin β (blockOf β i)).symm ⟨i, rfl⟩)).1 = i := by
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
  | (try unfold fiberFin; try unfold blockOf; try unfold symm; first | rfl | omega | ring | norm_num | simp_all | grind)
