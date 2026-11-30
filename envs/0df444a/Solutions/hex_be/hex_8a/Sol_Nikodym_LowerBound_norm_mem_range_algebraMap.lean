-- Prove2me | solution 1 for Nikodym.LowerBound.norm_mem_range_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:10:00.978792+00:00
-- url     : https://prove2.me/submissions/463b626c-d62f-44c0-9c19-f373b0c53db8

import Definitions.hex_a7.hex_2a.Def_Nikodym_LowerBound_Algebra_NormalizationSetting
import Definitions.hex_1b.hex_d4.Def_Nikodym_LowerBound_Algebra_GradedNorm
import Theorems.hex_7c.hex_7b.Thm_P2M_Nikodym_LowerBound_finite_of_pow_idealOfVars_le__3b0dc52104ee


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {n s : ℕ} {J : Ideal (MvPolynomial (Fin n) K)}
  {y : Fin s → MvPolynomial (Fin n) K}
set_option synthInstance.maxHeartbeats 80000
namespace Nikodym.LowerBound
theorem _root_.solution
    (hJh : J.IsHomogeneous (homogeneousSubmodule (Fin n) K)) (hy : ∀ i, (y i).IsHomogeneous 1)
    {N : ℕ} (hN : idealOfVars (Fin n) K ^ N ≤ J ⊔ Ideal.span (Set.range y)) [J.IsPrime]
    [Algebra (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J)]
    (halg : algebraMap (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) =
      (MvPolynomial.aeval fun i ↦ Ideal.Quotient.mk J (y i)).toRingHom)
    [Algebra (FractionRing (MvPolynomial (Fin s) K)) (FractionRing (MvPolynomial (Fin n) K ⧸ J))]
    [IsScalarTower (MvPolynomial (Fin s) K) (FractionRing (MvPolynomial (Fin s) K))
      (FractionRing (MvPolynomial (Fin n) K ⧸ J))]
    (F : MvPolynomial (Fin n) K ⧸ J) :
    ∃ c : MvPolynomial (Fin s) K,
      algebraMap (MvPolynomial (Fin s) K) (FractionRing (MvPolynomial (Fin s) K)) c =
        Algebra.norm (FractionRing (MvPolynomial (Fin s) K))
          (algebraMap (MvPolynomial (Fin n) K ⧸ J)
            (FractionRing (MvPolynomial (Fin n) K ⧸ J)) F) := by
  haveI : Module.Finite (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) :=
    finite_of_pow_idealOfVars_le' hJh hy hN halg
  have hF : IsIntegral (MvPolynomial (Fin s) K)
      (algebraMap (MvPolynomial (Fin n) K ⧸ J) (FractionRing (MvPolynomial (Fin n) K ⧸ J)) F) :=
    (IsIntegral.of_finite (MvPolynomial (Fin s) K) F).map
      (IsScalarTower.toAlgHom (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J)
        (FractionRing (MvPolynomial (Fin n) K ⧸ J)))
  exact IsIntegrallyClosed.isIntegral_iff.mp
    (Algebra.isIntegral_norm (FractionRing (MvPolynomial (Fin s) K)) hF)
end Nikodym.LowerBound
