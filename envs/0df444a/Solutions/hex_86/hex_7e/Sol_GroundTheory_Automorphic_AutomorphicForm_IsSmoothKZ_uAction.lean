-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.IsSmoothKZ.uAction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:39:04.33127+00:00
-- url     : https://prove2.me/submissions/4a0eca2c-a920-40b8-8606-494fb4642625

import Mathlib
import Definitions.hex_12.hex_f2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Translation
import Definitions.hex_70.hex_c3.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_SmoothKZ
import Theorems.hex_c1.hex_92.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmoothKZ_isSmooth_uAction
import Theorems.hex_d9.hex_c7.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmoothKZ_isKFinite_uAction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open Reduction
namespace GroundTheory.Automorphic.AutomorphicForm
namespace IsSmoothKZ
theorem _root_.solution {φ : AdelicGLn.AdelicGL K n → ℂ} (hφ : IsSmoothKZ φ) (u : UEnv K n) :
    IsSmoothKZ (AutomorphicForm.uAction u ⟨φ, hφ.isSmooth.1⟩ : AdelicGLn.AdelicGL K n → ℂ) where
  isLeftInvariant := IsLeftInvariant.uAction hφ.isLeftInvariant u
  isSmooth := hφ.isSmooth_uAction u
  isKFinite := hφ.isKFinite_uAction u
  isZFinite := hφ.isZFinite.uAction u
end IsSmoothKZ
end GroundTheory.Automorphic.AutomorphicForm
