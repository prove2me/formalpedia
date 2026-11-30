-- Prove2me | solution 1 for GroundTheory.Automorphic.Anisotropic.ofResVec_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:20:30.155588+00:00
-- url     : https://prove2.me/submissions/43e5ca13-5705-48e7-9df9-53151d7f4898

import Mathlib
import Definitions.hex_d3.hex_48.Def_GroundTheory_AutomorphicForms_AnisotropicUnitaryRes
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
import Definitions.hex_8d.hex_c0.Def_GroundTheory_AutomorphicForms_AnisotropicUnitaryHeight
import Theorems.hex_ed.hex_f8.Thm_GroundTheory_Automorphic_Anisotropic_resVec_baseMap
import Theorems.hex_b6.hex_ef.Thm_GroundTheory_Automorphic_Anisotropic_resVec_injective
import Theorems.hex_ab.hex_90.Thm_GroundTheory_Automorphic_Anisotropic_resVec_ofResVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Module Matrix TensorProduct NumberField IsDedekindDomain
open scoped NumberField.AdeleRing
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Anisotropic
variable {K E : Type*} [Field K] [CommRing E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι E)
variable {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Basis κ K E)
local notation "𝒩" => Fintype.card (ι × κ)
variable (R : Type*) [CommRing R] [Algebra K R] {R' : Type*} [CommRing R'] [Algebra K R']
variable {R}
variable (R)
variable {R}
namespace GroundTheory.Automorphic.Anisotropic
theorem _root_.solution (f : R →ₐ[K] R') (y : Fin 𝒩 → R) :
    ofResVec b R' (f ∘ y) = fun i => baseMap f (ofResVec b R y i) := by
  apply resVec_injective b R'
  rw [resVec_ofResVec, resVec_baseMap, resVec_ofResVec]
end GroundTheory.Automorphic.Anisotropic
