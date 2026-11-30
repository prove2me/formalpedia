-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.IsLeftInvariant.unipGL_vadd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:32:02.212143+00:00
-- url     : https://prove2.me/submissions/b107bda7-f27f-4ffa-a95c-36e6d3501711

import Mathlib
import Definitions.hex_6f.hex_79.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Uniform
import Definitions.hex_81.hex_78.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasure
import Definitions.hex_2d.hex_c1.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_ConstantTerm
import Theorems.hex_3c.hex_fe.Thm_GroundTheory_Automorphic_AutomorphicForm_unipGL_add
import Theorems.hex_01.hex_cb.Thm_GroundTheory_Automorphic_AutomorphicForm_diagonal_unipGL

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
variable {K : Type*} [Field K] [NumberField K] {n r : ℕ}
variable (K n r)
variable {K n r}
namespace GroundTheory.Automorphic.AutomorphicForm
namespace IsLeftInvariant
theorem _root_.solution {φ : AdelicGLn.AdelicGL K n → ℂ} (hφ : IsLeftInvariant φ)
    (g : AdelicGLn.AdelicGL K n) (ξ : unipLattice K n r) (X : UPos n r → 𝔸[K]) :
    φ (unipGL (ξ +ᵥ X) * g) = φ (unipGL X * g) := by
  obtain ⟨_, ξ, rfl⟩ := ξ
  change φ (unipGL ((fun p => algebraMap K 𝔸[K] (ξ p)) + X) * g) = _
  rw [unipGL_add, ← diagonal_unipGL, mul_assoc, hφ]
end IsLeftInvariant
end GroundTheory.Automorphic.AutomorphicForm
