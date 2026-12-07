-- Prove2me | solution 2 for GroundTheory.Automorphic.RightCosetSpace.mem_centralizerLattice
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:24:30.433643+00:00
-- url     : https://prove2.me/submissions/e398400a-52c7-4999-9e4a-ad74b4bbd607

import Mathlib
import Definitions.hex_5a.hex_8a.Def_GroundTheory_AutomorphicForms_TraceFormulaGeometric
import Definitions.hex_90.hex_a2.Def_GroundTheory_AutomorphicForms_TraceFormulaCentralizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter Set Function
open scoped ENNReal Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RightCosetSpace
variable {G : Type*} [Group G]
theorem solution {Γ : Subgroup G} {γ : G} {h : Subgroup.centralizer {γ}} :
    h ∈ centralizerLattice Γ γ ↔ (h : G) ∈ Γ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
