-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.leviProj_mem_blockUpper_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T17:02:39.953402+00:00
-- url     : https://prove2.me/submissions/17ed0444-5973-4a80-9007-46e22a9c5590

import Mathlib
import Definitions.hex_61.hex_4f.Def_GroundTheory_AutomorphicForms_GeometricLemmaJacquetCell
import Definitions.hex_6a.hex_a6.Def_GroundTheory_AutomorphicForms_GeometricLemmaCellSurjective
import Theorems.hex_36.hex_3b.Thm_GroundTheory_Automorphic_Parabolic_EntryBound_leviProj
import Theorems.hex_c1.hex_2a.Thm_GroundTheory_Automorphic_Parabolic_leviProj_apply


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
open Matrix Iwasawa GLnLocal ValuativeRel Topology Set DoubleCoset Filter
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {β γ : Fin n → ℕ} {w : Equiv.Perm (Fin n)}
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution {x : GL (Fin n) F} (hxQ : x ∈ blockUpper F n γ)
    (hxP : x ∈ blockUpper F n (β ∘ w)) :
    ((leviProj F n γ ⟨x, hxQ⟩ : levi F n γ) : GL (Fin n) F) ∈ blockUpper F n (β ∘ w) := by
  intro i j hij
  show ((leviProj F n γ ⟨x, hxQ⟩ : levi F n γ) : GL (Fin n) F) i j = 0
  rw [leviProj_apply]
  split_ifs
  · exact hxP hij
  · rfl
end GroundTheory.Automorphic.Parabolic
