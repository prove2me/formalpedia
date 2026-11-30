-- Prove2me | solution 1 for GlobalTheory.BaseRing.etale_of_adjoin_root_of_unity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:49:16.819523+00:00
-- url     : https://prove2.me/submissions/3be24214-95d2-4393-aaaf-cf8ce9f7b062

import Mathlib
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_79.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEquivalenceFiniteEtaleBaseChangeResidueField
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_7a.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmModelCoefficientInclusionsEtaleOpenImmersion
import Theorems.hex_49.hex_f0.Thm_GlobalTheory_etale_adjoinRoot_of_isUnit_derivative


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
noncomputable section
open GlobalTheory GlobalTheory.BaseRing
open Polynomial
namespace GlobalTheory.BaseRing
theorem _root_.solution {R B : Type} [CommRing R] [CommRing B] [IsDomain R] [IsDomain B]
    [IsIntegrallyClosed R] [Algebra R B] (hinj : Function.Injective (algebraMap R B)) (x : B)
    (hx : Algebra.adjoin R {x} = ⊤) (n : ℕ) (hn : 0 < n) (h1 : x ^ n = 1) (hu : IsUnit (n : B)) :
    Algebra.Etale R B ∧ Module.Finite R B := by
  have : FaithfulSMul R B := (faithfulSMul_iff_algebraMap_injective R B).mpr hinj
  have hroot : aeval x (X ^ n - C 1 : R[X]) = 0 := by simp [h1]
  have hint : IsIntegral R x := ⟨_, monic_X_pow_sub_C 1 hn.ne', hroot⟩
  let e : AdjoinRoot (minpoly R x) ≃ₐ[R] B :=
    (minpoly.equivAdjoin hint).trans ((Subalgebra.equivOfEq _ _ hx).trans Subalgebra.topEquiv)
  have he : ∀ p : R[X], e (AdjoinRoot.mk _ p) = aeval x p := by
    intro p
    have : e (AdjoinRoot.root _) = x := by
      change ((AdjoinRoot.Minpoly.toAdjoin R x (AdjoinRoot.root _) : Algebra.adjoin R {x}) : B) = x
      simp [AdjoinRoot.Minpoly.toAdjoin]
    rw [← AdjoinRoot.aeval_eq, ← aeval_algHom_apply, this]
  obtain ⟨g, hg⟩ := minpoly.isIntegrallyClosed_dvd hint hroot
  have hd : IsUnit (aeval x (derivative (minpoly R x))) := by
    have h2 := congrArg (fun p => aeval x (derivative p)) hg
    simp only [derivative_mul, map_add, map_mul, minpoly.aeval, zero_mul, add_zero, derivative_sub,
      derivative_X_pow, derivative_C, sub_zero, aeval_C, map_pow, aeval_X, map_natCast] at h2
    have hxu : IsUnit x := IsUnit.of_pow_eq_one h1 hn.ne'
    exact isUnit_of_mul_isUnit_left (h2 ▸ hu.mul (hxu.pow _))
  have het : Algebra.Etale R (AdjoinRoot (minpoly R x)) := by
    apply GlobalTheory.etale_adjoinRoot_of_isUnit_derivative (minpoly.monic hint)
    rw [← he] at hd
    simpa using hd.map e.symm
  have hfin : Module.Finite R (AdjoinRoot (minpoly R x)) := (minpoly.monic hint).finite_adjoinRoot
  exact ⟨.of_equiv e, Module.Finite.equiv e.toLinearEquiv⟩
end GlobalTheory.BaseRing
