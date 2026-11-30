-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.isCuspidal_iff_constantTermPar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:36:14.240032+00:00
-- url     : https://prove2.me/submissions/a6b30ed0-c404-4728-ab7a-a4cc1e43a5ec

import Mathlib
import Definitions.hex_2d.hex_c1.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_ConstantTerm
import Definitions.hex_2f.hex_14.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableParabolic
import Theorems.hex_fd.hex_55.Thm_GroundTheory_Automorphic_AutomorphicForm_constantTermPar_singleton
import Theorems.hex_34.hex_64.Thm_GroundTheory_Automorphic_AutomorphicForm_IsCuspidal_constantTermPar_eq_zero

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
theorem _root_.solution {φ : AdelicGLn.AdelicGL K n → ℂ} (hφ : Continuous φ) :
    IsCuspidal φ ↔
      ∀ S : Finset ℕ, (∃ s ∈ S, 0 < s ∧ s < n) → ∀ g, constantTermPar S φ g = 0 := by
  refine ⟨fun h S hS g => h.constantTermPar_eq_zero hφ hS g, fun h r hr hrn g => ?_⟩
  rw [← constantTermPar_singleton]
  exact h {r} ⟨r, Finset.mem_singleton_self r, hr, hrn⟩ g
end GroundTheory.Automorphic.AutomorphicForm
