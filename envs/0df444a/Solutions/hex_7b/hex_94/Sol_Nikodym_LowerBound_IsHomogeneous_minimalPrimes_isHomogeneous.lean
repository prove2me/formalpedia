-- Prove2me | solution 1 for Nikodym.LowerBound.IsHomogeneous.minimalPrimes_isHomogeneous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:49:09.241572+00:00
-- url     : https://prove2.me/submissions/cde99765-8296-4e34-9a8e-9d03b03119ce

import Definitions.hex_a1.hex_d5.Def_Nikodym_LowerBound_Algebra_DimensionExtra
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Ideal
attribute [local instance] MvPolynomial.gradedAlgebra
variable {ι σ A : Type*} [CommRing A] [AddCommMonoid ι] [LinearOrder ι]
  [IsOrderedCancelAddMonoid ι] [SetLike σ A] [AddSubmonoidClass σ A] (𝒜 : ι → σ) [GradedRing 𝒜]
namespace Nikodym.LowerBound
namespace IsHomogeneous
theorem _root_.solution {J : Ideal A} (hJ : J.IsHomogeneous 𝒜)
    {q : Ideal A} (hq : q ∈ J.minimalPrimes) : q.IsHomogeneous 𝒜 := by
  have hprime : (q.homogeneousCore 𝒜).toIdeal.IsPrime := hq.1.1.homogeneousCore
  have hJq : J ≤ (q.homogeneousCore 𝒜).toIdeal :=
    hJ.toIdeal_homogeneousCore_eq_self.symm.trans_le (Ideal.homogeneousCore_mono 𝒜 hq.1.2)
  have heq : (q.homogeneousCore 𝒜).toIdeal = q :=
    le_antisymm (Ideal.toIdeal_homogeneousCore_le 𝒜 q)
      (hq.2 ⟨hprime, hJq⟩ (Ideal.toIdeal_homogeneousCore_le 𝒜 q))
  rw [← heq]
  exact (q.homogeneousCore 𝒜).isHomogeneous
end IsHomogeneous
end Nikodym.LowerBound
