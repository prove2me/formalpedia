-- Prove2me | solution 1 for Nikodym.LowerBound.exists_conductor_of_pow_idealOfVars_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:07:48.908267+00:00
-- url     : https://prove2.me/submissions/d2669ffe-b465-43ef-810e-d1b661d2e6ca

import Definitions.hex_a7.hex_2a.Def_Nikodym_LowerBound_Algebra_NormalizationSetting
import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber
import Theorems.hex_3a.hex_10.Thm_Nikodym_LowerBound_exists_conductor
import Theorems.hex_7c.hex_7b.Thm_P2M_Nikodym_LowerBound_finite_of_pow_idealOfVars_le__3b0dc52104ee


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {n s : ℕ} {J : Ideal (MvPolynomial (Fin n) K)}
  {y : Fin s → MvPolynomial (Fin n) K}
attribute [local instance] FractionRing.liftAlgebra MvPolynomial.gradedAlgebra
set_option synthInstance.maxHeartbeats 200000
namespace Nikodym.LowerBound
theorem _root_.solution [J.IsPrime]
    (hJh : J.IsHomogeneous (homogeneousSubmodule (Fin n) K)) {N : ℕ}
    (hy : ∀ i, (y i).IsHomogeneous 1)
    (hN : idealOfVars (Fin n) K ^ N ≤ J ⊔ Ideal.span (Set.range y))
    [Algebra (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J)]
    [FaithfulSMul (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J)]
    (halg : algebraMap (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) =
      (MvPolynomial.aeval fun i ↦ Ideal.Quotient.mk J (y i)).toRingHom)
    {Δ : ℕ} {r : Fin Δ → MvPolynomial (Fin n) K ⧸ J}
    (hb : ∃ b : Module.Basis (Fin Δ) (FractionRing (MvPolynomial (Fin s) K))
        (FractionRing (MvPolynomial (Fin n) K ⧸ J)),
      ∀ i, b i = algebraMap (MvPolynomial (Fin n) K ⧸ J) _ (r i)) :
    ∃ c : MvPolynomial (Fin s) K, c ≠ 0 ∧ ∀ x : MvPolynomial (Fin n) K ⧸ J,
      c • x ∈ Submodule.span (MvPolynomial (Fin s) K) (Set.range r) := by
  haveI := finite_of_pow_idealOfVars_le' hJh hy hN halg
  exact exists_conductor hb
end Nikodym.LowerBound
