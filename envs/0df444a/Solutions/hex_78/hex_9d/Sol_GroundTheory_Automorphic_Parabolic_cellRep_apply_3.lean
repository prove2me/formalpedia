-- Prove2me | solution 3 for GroundTheory.Automorphic.Parabolic.cellRep_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:41:15.96461+00:00
-- url     : https://prove2.me/submissions/4aa2d72e-41cd-4741-973a-5754f03f5929

import Mathlib
import Definitions.hex_c5.hex_64.Def_GroundTheory_AutomorphicForms_GeometricLemmaCompact
import Definitions.hex_1c.hex_4e.Def_GroundTheory_AutomorphicForms_GeometricLemmaAverage
import Definitions.hex_c4.hex_92.Def_GroundTheory_AutomorphicForms_GeometricLemmaCellGroups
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
open Matrix Iwasawa GLnLocal ValuativeRel Topology Set DoubleCoset
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {β : Fin n → ℕ} (w : Equiv.Perm (Fin n))
variable {W : Type*} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ (levi F n β) W)
theorem solution (x : blockUpper F n (β ∘ w)) (v : W) :
    cellRep β w σ x v = inflateTwist F n β σ (permConj F β w x) v := by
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
  | (try unfold cellRep; try unfold inflateTwist; try unfold permConj; first | rfl | simp_all | ring | omega | grind | aesop)
