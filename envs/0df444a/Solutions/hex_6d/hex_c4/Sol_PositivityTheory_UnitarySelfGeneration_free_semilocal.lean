-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.free_semilocal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T23:45:28.783035+00:00
-- url     : https://prove2.me/submissions/d5522e89-ca3d-4de2-a7f2-8a84c60d5ea1

import Mathlib
import Definitions.hex_8c.hex_4b.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwGFree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField TensorProduct
open PositivityTheory PositivityTheory.UnitarySelfGeneration
attribute [local instance] Algebra.TensorProduct.rightAlgebra
namespace PositivityTheory.UnitarySelfGeneration
theorem _root_.solution (A R : Type) [CommRing A] [IsLocalRing A] [CommRing R] [Algebra A R] [Module.Finite A R] :
    Finite (MaximalSpectrum R) := by
  haveI := (Algebra.QuasiFinite.finite_primesOver (R := A) (S := R)
    (IsLocalRing.maximalIdeal A)).to_subtype
  have hover : ∀ P : MaximalSpectrum R, IsLocalRing.maximalIdeal A = Ideal.under A P.asIdeal :=
    fun P =>
      haveI := P.isMaximal
      (IsLocalRing.eq_maximalIdeal
        (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := A) P.asIdeal)).symm
  exact Finite.of_injective (β := ↥((IsLocalRing.maximalIdeal A).primesOver R))
    (fun P => ⟨P.asIdeal, P.isMaximal.isPrime, Ideal.LiesOver.mk (hover P)⟩)
    (fun P Q h => MaximalSpectrum.ext (congrArg Subtype.val h))
end PositivityTheory.UnitarySelfGeneration
