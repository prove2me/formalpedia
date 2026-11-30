-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.IsSmoothKZ.rightTranslate_finEmb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:37:30.660311+00:00
-- url     : https://prove2.me/submissions/c3f5bc62-168e-4994-b895-61709f31b0fa

import Mathlib
import Definitions.hex_12.hex_f2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Translation
import Definitions.hex_70.hex_c3.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_SmoothKZ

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
theorem _root_.solution {φ : AdelicGLn.AdelicGL K n → ℂ} (hφ : IsSmoothKZ φ)
    (h : AdelicGLn.FiniteAdelicGL K n) : IsSmoothKZ (rightTranslate (finEmb K n h) φ) where
  isLeftInvariant := hφ.isLeftInvariant.translate _
  isSmooth := hφ.isSmooth.rightTranslate_finEmb h
  isKFinite := IsKFinite.rightTranslate_finEmb hφ.isSmooth hφ.isKFinite h
  isZFinite := hφ.isZFinite.map_rtFin h
end IsSmoothKZ
end GroundTheory.Automorphic.AutomorphicForm
