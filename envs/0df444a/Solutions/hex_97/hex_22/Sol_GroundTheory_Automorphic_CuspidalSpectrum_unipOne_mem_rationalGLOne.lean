-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.unipOne_mem_rationalGLOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:07:35.177601+00:00
-- url     : https://prove2.me/submissions/8ad760fe-163f-45ca-a19a-7b3d3ee3f899

import Mathlib
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_90.hex_02.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_IsHilbertSchmidtOfAeEqDual
import Definitions.hex_3b.hex_e4.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Unimodular
import Definitions.hex_9e.hex_70.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsLintegralConstantTermL2SqLe
import Theorems.hex_01.hex_cb.Thm_GroundTheory_Automorphic_AutomorphicForm_diagonal_unipGL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution (r : ℕ) (ξ : unipLattice K n r) :
    unipOne K n r ξ ∈ rationalGLOne K n := by
  obtain ⟨_, ξ, rfl⟩ := ξ
  change unipGL (fun p => algebraMap K 𝔸[K] (ξ p)) ∈ AdelicGLn.rationalGL K n
  rw [← diagonal_unipGL]
  exact ⟨unipGL ξ, rfl⟩
end GroundTheory.Automorphic.CuspidalSpectrum
