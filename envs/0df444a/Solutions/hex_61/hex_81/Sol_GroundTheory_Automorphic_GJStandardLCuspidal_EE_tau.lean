-- Prove2me | solution 1 for GroundTheory.Automorphic.GJStandardLCuspidal.EE_tau
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T00:30:22.952863+00:00
-- url     : https://prove2.me/submissions/6ae84fb2-72e3-44a7-b5bc-3a08fa872792

import Mathlib
import Definitions.hex_4a.hex_ee.Def_GroundTheory_AutomorphicForms_GL2_GJStandardL
import Definitions.hex_52.hex_48.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CuspidalRepBasic
import Definitions.hex_f2.hex_d5.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeSatakeRep
import Definitions.hex_d1.hex_0b.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLCuspidalGen
import Theorems.hex_b9.hex_f0.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_id
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_38.hex_13.Thm_GroundTheory_Global_RayClassGroup_finite
import Theorems.hex_a7.hex_f9.Thm_GroundTheory_LocalField_FormalGroup_Hom_one_apply
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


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
theorem _root_.solution (g : FiniteAdelicGL K n) (u : V) :
    EE D (Mx.τ g u) = TensorProduct.map LinearMap.id (D.toDecomposition.π₂ g) (EE D u) := by
  have h := Representation.IntertwiningMap.isIntertwining _ _ D.toDecomposition.equiv.toIntertwiningMap
    ((1 : FreeMonoid _), g) u
  have e1 : Mx.fullRep ((1 : FreeMonoid _), g) u = Mx.τ g u := by
    show Mx.gk.rep 1 (Mx.τ g u) = _
    rw [map_one, Module.End.one_apply]
  have e2 : outerTensor D.toDecomposition.π₁.rep D.toDecomposition.π₂ ((1 : FreeMonoid _), g) =
      TensorProduct.map LinearMap.id (D.toDecomposition.π₂ g) := by
    show TensorProduct.map (D.toDecomposition.π₁.rep 1) (D.toDecomposition.π₂ g) = _
    rw [map_one]
    rfl
  rw [← e1]
  exact h.trans (by rw [e2]; rfl)
end GroundTheory.Automorphic.GJStandardLCuspidal
