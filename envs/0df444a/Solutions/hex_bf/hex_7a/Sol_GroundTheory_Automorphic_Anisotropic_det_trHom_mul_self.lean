-- Prove2me | solution 1 for GroundTheory.Automorphic.Anisotropic.det_trHom_mul_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:18:08.484771+00:00
-- url     : https://prove2.me/submissions/f6787821-3d7a-4b16-99cd-a703b75dee27

import Mathlib
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AnisotropicRestrict
import Definitions.hex_86.hex_1e.Def_GroundTheory_AutomorphicForms_AdelicUnitaryGroups
import Definitions.hex_d3.hex_48.Def_GroundTheory_AutomorphicForms_AnisotropicUnitaryRes
import Theorems.hex_c4.hex_84.Thm_GroundTheory_Automorphic_Anisotropic_trHom_val
import Theorems.hex_86.hex_4c.Thm_GroundTheory_Automorphic_Anisotropic_det_resHom
import Theorems.hex_f7.hex_20.Thm_GroundTheory_Automorphic_Anisotropic_det_rmat_conjBase
import Theorems.hex_bf.hex_44.Thm_GroundTheory_Automorphic_Anisotropic_conjBase_det_mul_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Module Matrix TensorProduct
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Anisotropic
variable {K E : Type*} [Field K] [CommRing E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Basis κ K E)
variable (R : Type*) [CommRing R] [Algebra K R] {R' : Type*} [CommRing R'] [Algebra K R']
local notation "𝒩" => Fintype.card (ι × κ)
variable {R}
variable (R)
variable {R}
variable (R)
namespace GroundTheory.Automorphic.Anisotropic
theorem _root_.solution (H : Matrix ι ι E) (hH : IsUnit H.det) (g : unitaryPoints K E H R) :
    (trHom b R (g : GL ι (R ⊗[K] E)) : Matrix (Fin 𝒩) (Fin 𝒩) R).det *
      (trHom b R (g : GL ι (R ⊗[K] E)) : Matrix (Fin 𝒩) (Fin 𝒩) R).det = 1 := by
  rw [trHom_val, det_resHom, det_transpose]
  have h := conjBase_det_mul_det R H hH g⁻¹
  have e : (((g⁻¹ : unitaryPoints K E H R) : GL ι (R ⊗[K] E)) : Matrix ι ι (R ⊗[K] E)) =
      (↑(g : GL ι (R ⊗[K] E))⁻¹ : Matrix ι ι (R ⊗[K] E)) := rfl
  rw [e] at h
  conv_lhs => arg 1; rw [← det_rmat_conjBase b R]
  rw [← det_mul, ← rmat_mul, h, rmat_one, det_one]
end GroundTheory.Automorphic.Anisotropic
