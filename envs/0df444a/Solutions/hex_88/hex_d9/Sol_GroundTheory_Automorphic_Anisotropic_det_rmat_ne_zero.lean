-- Prove2me | solution 1 for GroundTheory.Automorphic.Anisotropic.det_rmat_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:15:14.638477+00:00
-- url     : https://prove2.me/submissions/6ba5e6d8-e808-4583-9020-eee65e1a06c2

import Mathlib
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AnisotropicRestrict
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
import Definitions.hex_3c.hex_74.Def_GroundTheory_AutomorphicForms_AnisotropicDivision
import Theorems.hex_47.hex_9c.Thm_P2M_GroundTheory_Automorphic_Anisotropic_isUnit_of_ne_zero__52b683628c92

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
variable {K : Type*} [Field K] {κ : Type*} [Fintype κ] [DecidableEq κ]
variable [NumberField K] {D : Type*} [DivisionRing D] [Algebra K D] {d : ℕ} (b : Basis (Fin d) K D)
namespace GroundTheory.Automorphic.Anisotropic
theorem _root_.solution {ξ : K ⊗[K] D} (h : ξ ≠ 0) : (rmat b K ξ).det ≠ 0 := by
  obtain ⟨u, rfl⟩ := isUnit_of_ne_zero' h
  have : (rmat b K u).det * (rmat b K ↑u⁻¹).det = 1 := by
    rw [← det_mul, ← rmat_mul, u.mul_inv, rmat_one, det_one]
  exact left_ne_zero_of_mul_eq_one this
end GroundTheory.Automorphic.Anisotropic
