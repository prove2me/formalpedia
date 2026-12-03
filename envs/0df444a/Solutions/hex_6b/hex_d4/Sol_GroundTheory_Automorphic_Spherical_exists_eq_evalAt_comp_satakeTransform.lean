-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.exists_eq_evalAt_comp_satakeTransform
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:03:21.868953+00:00
-- url     : https://prove2.me/submissions/6ae3e386-e817-4b1b-b90e-a484b7edd529

import Mathlib
import Definitions.hex_ea.hex_ec.Def_GroundTheory_AutomorphicForms_SatakeTriangular
import Definitions.hex_69.hex_22.Def_GroundTheory_AutomorphicForms_Spherical
import Definitions.hex_d1.hex_9b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsSideLast
import Definitions.hex_74.hex_40.Def_GroundTheory_AutomorphicForms_Satake
import Theorems.hex_44.hex_5d.Thm_GroundTheory_Automorphic_Spherical_sphericalCharacter_unramifiedChar_eq
import Theorems.hex_cc.hex_1b.Thm_GroundTheory_Automorphic_Spherical_exists_ker_sphericalCharacter_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
universe u
open GroundTheory GroundTheory.Automorphic
open MeasureTheory GLnLocal Iwasawa HeckeAlgebra HeckeAlgebraLevel AddMonoidAlgebra
open GroundTheory.Automorphic.Spherical
variable {n : ℕ}
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution
    (ω : SphericalHecke μ (F := F) (n := n) →ₐ[ℂ] ℂ) :
    ∃ z : Fin n → ℂˣ, ω = (evalAt z).comp (satakeTransform μ) := by
  have hsurj : Function.Surjective ω := fun c => ⟨algebraMap ℂ _ c, AlgHom.commutes ω c⟩
  have : (RingHom.ker ω).IsMaximal := RingHom.ker_isMaximal_of_surjective _ hsurj
  obtain ⟨w, hw⟩ := exists_ker_sphericalCharacter_eq (μ := μ) (RingHom.ker ω)
  refine ⟨w * (halfPoint F n)⁻¹, AlgHom.ext fun h => ?_⟩
  rw [AlgHom.comp_apply, ← sphericalCharacter_unramifiedChar_eq]
  have hmem : h - algebraMap ℂ _ (ω h) ∈ RingHom.ker ω := by
    rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
      sub_self]
  rw [← hw, RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
    sub_eq_zero] at hmem
  exact hmem.symm
end GroundTheory.Automorphic.Spherical
