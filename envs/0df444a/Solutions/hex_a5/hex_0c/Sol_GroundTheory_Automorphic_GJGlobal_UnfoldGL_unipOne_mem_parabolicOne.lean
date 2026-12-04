-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.UnfoldGL.unipOne_mem_parabolicOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:57:31.013112+00:00
-- url     : https://prove2.me/submissions/1f9902f2-89e0-4ddc-9aed-6453b11a4470

import Mathlib
import Definitions.hex_f7.hex_a7.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalDefs
import Definitions.hex_fa.hex_53.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfoldCount
import Definitions.hex_b6.hex_62.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfoldRank
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_9e.hex_70.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsLintegralConstantTermL2SqLe
import Definitions.hex_ef.hex_c2.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfoldSetup
import Theorems.hex_b5.hex_f0.Thm_GroundTheory_Automorphic_GJGlobal_UnfoldGL_isBlockUpper_unipMatrix
import Theorems.hex_c7.hex_11.Thm_GroundTheory_Automorphic_AutomorphicForm_coe_unipGL_inv
import Theorems.hex_01.hex_cb.Thm_GroundTheory_Automorphic_AutomorphicForm_diagonal_unipGL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Function NumberField
open scoped ENNReal NNReal NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJGlobal
noncomputable section
open GroundTheory.Automorphic.GJGlobal.UnfoldGL
open Reduction AutomorphicForm RightCosetSpace RankDecomp CuspidalSpectrum
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.GJGlobal.UnfoldGL
theorem _root_.solution {k : ℕ} {ξ : UPos n k → 𝔸[K]} (hξ : ξ ∈ unipLattice K n k) :
    unipOne K n k ξ ∈ parabolicOne K n k := by
  obtain ⟨ξ₀, rfl⟩ := hξ
  refine mem_parabolicOne_iff.2 ⟨unipGL ξ₀, ⟨?_, ?_⟩, Subtype.ext (diagonal_unipGL ξ₀)⟩
  · rw [coe_unipGL]
    exact isBlockUpper_unipMatrix ξ₀
  · rw [coe_unipGL_inv]
    exact isBlockUpper_unipMatrix (-ξ₀)
end GroundTheory.Automorphic.GJGlobal.UnfoldGL
