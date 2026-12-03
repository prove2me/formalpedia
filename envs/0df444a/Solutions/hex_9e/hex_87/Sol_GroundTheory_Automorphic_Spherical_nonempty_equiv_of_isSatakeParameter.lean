-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.nonempty_equiv_of_isSatakeParameter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:05:43.789445+00:00
-- url     : https://prove2.me/submissions/b33a78f4-3d98-4352-83bf-2808f9c86593

import Mathlib
import Definitions.hex_ea.hex_ec.Def_GroundTheory_AutomorphicForms_SatakeTriangular
import Definitions.hex_69.hex_22.Def_GroundTheory_AutomorphicForms_Spherical
import Definitions.hex_d1.hex_9b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsSideLast
import Definitions.hex_74.hex_40.Def_GroundTheory_AutomorphicForms_Satake
import Theorems.hex_29.hex_85.Thm_GroundTheory_Automorphic_Spherical_smul_fixedVectors_eq
import Theorems.hex_c5.hex_a4.Thm_GroundTheory_Automorphic_Spherical_finrank_fixedVectors_eq_one
import Theorems.hex_ab.hex_04.Thm_GroundTheory_Automorphic_GLnLocal_isCompact_integralGL
import Theorems.hex_66.hex_66.Thm_GroundTheory_Automorphic_HeckeAlgebra_nonempty_equiv_of_fixedVectors_equiv
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans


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
theorem _root_.solution {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (GL (Fin n) F) V}
    {σ : Representation ℂ (GL (Fin n) F) W} (hρ : IsSmooth ρ) (hσ : IsSmooth σ) [ρ.IsIrreducible]
    [σ.IsIrreducible] (hKρ : fixedVectors ρ (integralGL F n) ≠ ⊥)
    (hKσ : fixedVectors σ (integralGL F n) ≠ ⊥) {z : Fin n → ℂˣ} (hzρ : IsSatakeParameter ρ μ z)
    (hzσ : IsSatakeParameter σ μ z) : Nonempty (ρ.Equiv σ) := by
  have hKc := isCompact_integralGL F n
  have hKo := isOpen_integralGL F n
  have h1 := finrank_fixedVectors_eq_one hρ hKρ
  have h2 := finrank_fixedVectors_eq_one hσ hKσ
  have : FiniteDimensional ℂ (fixedVectors ρ (integralGL F n)) :=
    Module.finite_of_finrank_pos (by rw [h1]; exact one_pos)
  have : FiniteDimensional ℂ (fixedVectors σ (integralGL F n)) :=
    Module.finite_of_finrank_pos (by rw [h2]; exact one_pos)
  let f : fixedVectors ρ (integralGL F n) ≃ₗ[ℂ] fixedVectors σ (integralGL F n) :=
    LinearEquiv.ofFinrankEq _ _ (h1.trans h2.symm)
  let e : fixedVectors ρ (integralGL F n) ≃ₗ[SphericalHecke μ (F := F) (n := n)]
      fixedVectors σ (integralGL F n) :=
    { toFun := f
      invFun := f.symm
      map_add' := f.map_add
      map_smul' := fun h v => by
        rw [RingHom.id_apply, smul_fixedVectors_eq hzρ, smul_fixedVectors_eq hzσ, f.map_smul]
      left_inv := f.left_inv
      right_inv := f.right_inv }
  exact nonempty_equiv_of_fixedVectors_equiv hKc hKo hρ hσ hKρ e
end GroundTheory.Automorphic.Spherical
