-- Prove2me | solution 1 for Nikodym.LowerBound.eq_top_of_sup_span_range_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:37:37.615373+00:00
-- url     : https://prove2.me/submissions/e2952ece-f6d0-498b-9c11-389eeb8d76fb

import Definitions.hex_a1.hex_d5.Def_Nikodym_LowerBound_Algebra_DimensionExtra
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Theorems.hex_3e.hex_51.Thm_Nikodym_LowerBound_sup_span_range_ne_top

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Ideal
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {n : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {J : Ideal (MvPolynomial (Fin n) K)}
    (hJh : J.IsHomogeneous (homogeneousSubmodule (Fin n) K)) {s : ℕ}
    {y : Fin s → MvPolynomial (Fin n) K} (hy : ∀ i, (y i).IsHomogeneous 1)
    (h : J ⊔ Ideal.span (Set.range y) = ⊤) : J = ⊤ := by
  by_contra hJ
  exact sup_span_range_ne_top hJ hJh hy h
end Nikodym.LowerBound
