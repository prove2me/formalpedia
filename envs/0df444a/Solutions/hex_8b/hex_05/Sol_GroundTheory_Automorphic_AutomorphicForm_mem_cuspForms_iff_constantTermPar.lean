-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.mem_cuspForms_iff_constantTermPar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:36:00.387761+00:00
-- url     : https://prove2.me/submissions/6c89241e-a78f-4398-bffd-3854b631aa54

import Mathlib
import Definitions.hex_2d.hex_c1.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_ConstantTerm
import Definitions.hex_2f.hex_14.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableParabolic
import Theorems.hex_4f.hex_fa.Thm_GroundTheory_Automorphic_AutomorphicForm_isCuspidal_iff_constantTermPar
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_1a.hex_1a.Thm_GroundTheory_Automorphic_AutomorphicForm_mem_cuspForms
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n : ℕ} {S : Finset ℕ}
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution {φ : AdelicGLn.AdelicGL K n → ℂ} :
    φ ∈ cuspForms K n ↔ IsAutomorphicForm φ ∧
      ∀ S : Finset ℕ, (∃ s ∈ S, 0 < s ∧ s < n) → ∀ g, constantTermPar S φ g = 0 := by
  rw [mem_cuspForms]
  exact ⟨fun h => ⟨h.1, (isCuspidal_iff_constantTermPar h.1.continuous).1 h.2⟩,
    fun h => ⟨h.1, (isCuspidal_iff_constantTermPar h.1.continuous).2 h.2⟩⟩
end GroundTheory.Automorphic.AutomorphicForm
