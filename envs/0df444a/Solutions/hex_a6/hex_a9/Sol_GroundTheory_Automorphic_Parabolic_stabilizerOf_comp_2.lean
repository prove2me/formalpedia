-- Prove2me | solution 2 for GroundTheory.Automorphic.Parabolic.stabilizerOf_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:25:58.064659+00:00
-- url     : https://prove2.me/submissions/7c471c24-d0aa-4ddf-a086-d7cee809f8ef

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
variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H]
  [TopologicalSpace H] [IsTopologicalGroup H] (e : G ≃ₜ* H)
  {V : Type*} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ H V)
theorem solution (v : V) :
    (stabilizerOf (σ.comp e.toMulEquiv.toMonoidHom) v : Set G) = e ⁻¹' (stabilizerOf σ v : Set H) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
