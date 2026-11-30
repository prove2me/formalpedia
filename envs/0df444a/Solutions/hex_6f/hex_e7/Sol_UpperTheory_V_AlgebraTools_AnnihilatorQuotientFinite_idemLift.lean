-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.idemLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:20:22.194262+00:00
-- url     : https://prove2.me/submissions/483e70f7-4efe-4891-804d-13247c69bce9

import Mathlib
import Definitions.hex_88.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_IdemLift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
namespace UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
theorem _root_.solution :
    ∀ (R : Type) [CommRing R] (I : Ideal R) [IsAdicComplete I R] (x : R), x * x - x ∈ I → ∃ e : R, IsIdempotentElem e ∧ e - x ∈ I := by
  intro R _ I _ x hx
  have hm : (Polynomial.X ^ 2 - Polynomial.X : Polynomial R).Monic := by
    rcases subsingleton_or_nontrivial R with h | h
    · exact Polynomial.monic_of_subsingleton _
    apply Polynomial.Monic.sub_of_left (Polynomial.monic_X_pow 2)
    rw [Polynomial.degree_X_pow, Polynomial.degree_X]
    exact_mod_cast one_lt_two
  have h0 : Ideal.Quotient.mk I (x * x - x) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have hu : IsUnit (Ideal.Quotient.mk I (2 * x - 1)) := by
    refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk I (2 * x - 1)) ?_
    have : (2 * x - 1) * (2 * x - 1) = 4 * (x * x - x) + 1 := by ring
    rw [← map_mul, this, map_add, map_mul, h0, mul_zero, zero_add, map_one]
  obtain ⟨e, he, hex⟩ := HenselianRing.is_henselian (I := I) _ hm x
    (by simpa [sq] using hx)
    (by
      have : (Polynomial.derivative (Polynomial.X ^ 2 - Polynomial.X : Polynomial R)).eval x = 2 * x - 1 := by
        simp [Polynomial.derivative_X_pow]
        try norm_num
      rw [this]; exact hu)
  refine ⟨e, ?_, hex⟩
  have : e ^ 2 - e = 0 := by simpa using he
  unfold IsIdempotentElem
  linear_combination this
end UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
