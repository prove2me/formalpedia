-- Prove2me | solution 1 for P2M_Nikodym_LowerBound_finite_of_pow_idealOfVars_le__3b0dc52104ee
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:00:26.474274+00:00
-- url     : https://prove2.me/submissions/89f0e82e-d946-4fbf-af9f-e87e1dfe3df0

import Definitions.hex_a1.hex_d5.Def_Nikodym_LowerBound_Algebra_DimensionExtra
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Theorems.hex_f0.hex_11.Thm_Nikodym_LowerBound_span_image_mk_eq_top_of_pow_idealOfVars_le

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Ideal
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {n : ℕ}
set_option synthInstance.maxHeartbeats 80000
namespace Nikodym.LowerBound
theorem _root_.solution {J : Ideal (MvPolynomial (Fin n) K)}
    (hJh : J.IsHomogeneous (homogeneousSubmodule (Fin n) K)) {s N : ℕ}
    {y : Fin s → MvPolynomial (Fin n) K} (hy : ∀ i, (y i).IsHomogeneous 1)
    (hN : idealOfVars (Fin n) K ^ N ≤ J ⊔ Ideal.span (Set.range y))
    [Algebra (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J)]
    (halg : algebraMap (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) =
      (MvPolynomial.aeval fun i ↦ Ideal.Quotient.mk J (y i)).toRingHom) :
    Module.Finite (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) := by
  obtain ⟨gens, -, hspan⟩ := span_image_mk_eq_top_of_pow_idealOfVars_le hJh hy hN halg
  exact ⟨hspan ▸ Submodule.fg_span (gens.finite_toSet.image _)⟩
end Nikodym.LowerBound
