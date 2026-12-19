-- Prove2me | solution 1 for GroundTheory.Automorphic.GJStandardLCuspidal.tau_phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T00:33:21.142732+00:00
-- url     : https://prove2.me/submissions/3af38453-17e4-4e83-83e8-fe6c72434303

import Mathlib
import Definitions.hex_4a.hex_ee.Def_GroundTheory_AutomorphicForms_GL2_GJStandardL
import Definitions.hex_52.hex_48.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CuspidalRepBasic
import Definitions.hex_f2.hex_d5.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeSatakeRep
import Definitions.hex_d1.hex_0b.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLCuspidalGen
import Theorems.hex_61.hex_81.Thm_GroundTheory_Automorphic_GJStandardLCuspidal_EE_tau
import Theorems.hex_2f.hex_b0.Thm_GroundTheory_Automorphic_GJStandardLCuspidal_E2_intertwining
import Theorems.hex_e6.hex_0b.Thm_GroundTheory_Automorphic_AutomorphicForm_CuspidalAutomorphicRepresentation_ext
import Theorems.hex_db.hex_43.Thm_GroundTheory_Automorphic_GodementJacquet_RatFE_congr
import Theorems.hex_38.hex_13.Thm_GroundTheory_Global_RayClassGroup_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.HeckeAlgebra
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJStandardLCuspidal
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
open AutomorphicForm AdelicGLn RestrictedTensor PiTensorProduct
open scoped TensorProduct Classical
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {Mx : AdelicGKModule K n V} (D : AdelicDecomposition Mx)
  (a : D.toDecomposition.W₁) (x : ∀ v, D.finite.W v) (hx : IsRestricted D.finite.ξ x)
namespace GroundTheory.Automorphic.GJStandardLCuspidal
theorem _root_.solution {u : FiniteAdelicGL K n}
    (hu : ∀ v, D.finite.π v (finiteRestrictedEquiv K n u v) (x v) = x v) :
    Mx.τ u (phi D a x hx) = phi D a x hx := by
  apply (EE D).injective
  rw [EE_tau, phi, LinearEquiv.apply_symm_apply, TensorProduct.map_tmul, LinearMap.id_apply]
  congr 1
  apply (E2 D).injective
  rw [E2_intertwining, LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  show tensorRep _ D.finite.π (toRestricted K n u) (PiTensorProduct.tprod ℂ x) = _
  rw [tensorRep_tprod]
  congr 1
  funext v
  exact hu v
end GroundTheory.Automorphic.GJStandardLCuspidal
