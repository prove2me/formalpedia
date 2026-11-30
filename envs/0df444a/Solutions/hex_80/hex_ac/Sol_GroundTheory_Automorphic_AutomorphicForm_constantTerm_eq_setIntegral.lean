-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.constantTerm_eq_setIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:38:08.362161+00:00
-- url     : https://prove2.me/submissions/64399d60-eaf1-4b3d-8281-1cebdb79677a

import Mathlib
import Definitions.hex_6f.hex_79.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Uniform
import Definitions.hex_81.hex_78.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasure
import Definitions.hex_2d.hex_c1.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_ConstantTerm
import Theorems.hex_74.hex_e4.Thm_GroundTheory_Automorphic_AutomorphicForm_isAddFundamentalDomain_unipFundamentalDomain
import Theorems.hex_44.hex_ee.Thm_GroundTheory_Automorphic_AutomorphicForm_IsLeftInvariant_unipGL_vadd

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
theorem _root_.solution {φ : AdelicGLn.AdelicGL K n → ℂ} (hφ : IsLeftInvariant φ)
    {D : Set (UPos n r → 𝔸[K])}
    (hD : IsAddFundamentalDomain (unipLattice K n r) D (unipMeasure K n r))
    (g : AdelicGLn.AdelicGL K n) :
    constantTerm r φ g = ∫ X in D, φ (unipGL X * g) ∂unipMeasure K n r :=
  isAddFundamentalDomain_unipFundamentalDomain.setIntegral_eq hD fun ξ X => hφ.unipGL_vadd g ξ X
end GroundTheory.Automorphic.AutomorphicForm
