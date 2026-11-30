-- Prove2me | solution 1 for Nikodym.LowerBound.exists_mvPolynomial_algHom_injective_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:36:11.314133+00:00
-- url     : https://prove2.me/submissions/7dfed709-e251-4407-adec-3b17f117c9d7

import Mathlib
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Theorems.hex_52.hex_1a.Thm_Nikodym_LowerBound_ringKrullDim_eq_of_isIntegral
import Theorems.hex_f6.hex_cb.Thm_Nikodym_LowerBound_ringKrullDim_mvPolynomial_fin_eq

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable (K : Type*) [Field K] {A : Type*} [CommRing A] [IsDomain A] [Algebra K A]
  [Algebra.FiniteType K A]
variable (A)
namespace Nikodym.LowerBound
theorem _root_.solution :
    ∃ (s : ℕ) (g : MvPolynomial (Fin s) K →ₐ[K] A), Function.Injective g ∧
      (g : MvPolynomial (Fin s) K →+* A).IsIntegral ∧ ringKrullDim A = s := by
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg K A
  refine ⟨s, g, hinj, hint, ?_⟩
  letI : Algebra (MvPolynomial (Fin s) K) A := g.toRingHom.toAlgebra
  haveI : Algebra.IsIntegral (MvPolynomial (Fin s) K) A := ⟨hint⟩
  haveI : FaithfulSMul (MvPolynomial (Fin s) K) A :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  rw [ringKrullDim_eq_of_isIntegral (R := MvPolynomial (Fin s) K),
    ringKrullDim_mvPolynomial_fin_eq]
end Nikodym.LowerBound
