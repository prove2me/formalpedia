-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.exists_irreducible_isSatakeParameter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:05:14.031029+00:00
-- url     : https://prove2.me/submissions/750b2aad-215b-4b25-834b-84803acd486c

import Mathlib
import Definitions.hex_ea.hex_ec.Def_GroundTheory_AutomorphicForms_SatakeTriangular
import Definitions.hex_69.hex_22.Def_GroundTheory_AutomorphicForms_Spherical
import Definitions.hex_d1.hex_9b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsSideLast
import Definitions.hex_74.hex_40.Def_GroundTheory_AutomorphicForms_Satake
import Theorems.hex_f7.hex_a2.Thm_GroundTheory_Automorphic_Spherical_algebraMap_smul_fixedVectors
import Theorems.hex_ab.hex_04.Thm_GroundTheory_Automorphic_GLnLocal_isCompact_integralGL
import Theorems.hex_a7.hex_36.Thm_GroundTheory_Automorphic_HeckeAlgebra_HeckeAlgebraLevel_coe_smul_fixedVectors
import Theorems.hex_80.hex_26.Thm_GroundTheory_Automorphic_HeckeAlgebra_exists_irreducible_fixedVectors_equiv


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
theorem _root_.solution (z : Fin n → ℂˣ) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module ℂ V) (ρ : Representation ℂ (GL (Fin n) F) V),
      IsSmooth ρ ∧ ρ.IsIrreducible ∧ fixedVectors ρ (integralGL F n) ≠ ⊥ ∧
        IsSatakeParameter ρ μ z := by
  have hKc := isCompact_integralGL F n
  have hKo := isOpen_integralGL F n
  set ω := (evalAt z).comp (satakeTransform μ (F := F) (n := n))
  have hsurj : Function.Surjective ω := fun c => ⟨algebraMap ℂ _ c, AlgHom.commutes ω c⟩
  set I := RingHom.ker ω
  have hI : I.IsMaximal := RingHom.ker_isMaximal_of_surjective _ hsurj
  have : IsSimpleModule (SphericalHecke μ (F := F) (n := n)) (SphericalHecke μ (F := F) (n := n) ⧸ I) :=
    isSimpleModule_iff_isCoatom.2 (Ideal.isMaximal_def.1 hI)
  have : Nontrivial (SphericalHecke μ (F := F) (n := n) ⧸ I) :=
    IsSimpleModule.nontrivial (SphericalHecke μ (F := F) (n := n)) _
  obtain ⟨V, _, _, ρ, hρ, hirr, ⟨e⟩⟩ :=
    exists_irreducible_fixedVectors_equiv (μ := μ) hKc hKo (SphericalHecke μ (F := F) (n := n) ⧸ I)
  refine ⟨V, _, _, ρ, hρ, hirr, Submodule.nontrivial_iff_ne_bot.1 e.toEquiv.nontrivial,
    fun h v hv => ?_⟩
  have hq : ∀ m : SphericalHecke μ (F := F) (n := n) ⧸ I, h • m = ω h • m := by
    intro m
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective I m
    have hmem : h - algebraMap ℂ _ (ω h) ∈ I := by
      rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
        sub_self]
    rw [← sub_eq_zero, ← algebraMap_smul (SphericalHecke μ (F := F) (n := n)) (ω h), ← sub_smul,
      ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
    exact I.mul_mem_right a hmem
  have hv' : h • (⟨v, hv⟩ : fixedVectors ρ (integralGL F n)) = ω h • ⟨v, hv⟩ := by
    apply e.injective
    rw [e.map_smul, hq, ← algebraMap_smul (SphericalHecke μ (F := F) (n := n)) (ω h),
      ← e.map_smul, algebraMap_smul_fixedVectors]
  have := congrArg Subtype.val hv'
  rw [coe_smul_fixedVectors] at this
  exact this
end GroundTheory.Automorphic.Spherical
