-- Prove2me | solution 1 for GlobalTheory.exists_prime_natCast_mem_of_finiteType_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:38:06.398169+00:00
-- url     : https://prove2.me/submissions/38d1de8c-fc67-45c1-8daa-3d16b3b6c41e

import Mathlib
import Definitions.hex_57.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeEqBotOrMaximalIdealOfIsFieldAway
import Definitions.hex_91.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_FiniteAlgebraLocalCompletion
import Definitions.hex_b3.hex_fa.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_IntToRatA
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Theorems.hex_da.hex_35.Thm_GlobalTheory_finite_quotient_of_finiteType_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open IsLocalRing TensorProduct
namespace GlobalTheory
theorem _root_.solution {A : Type*} [CommRing A]
    [Algebra.FiniteType ℤ A] (m : Ideal A) [m.IsMaximal] : ∃ p : ℕ, p.Prime ∧ (p : A) ∈ m := by
  letI := Ideal.Quotient.field m
  haveI := finite_quotient_of_finiteType_int m
  obtain ⟨p, hp⟩ := CharP.exists (A ⧸ m)
  refine ⟨p, (CharP.char_is_prime_or_zero (A ⧸ m) p).resolve_right
    (CharP.char_ne_zero_of_finite (A ⧸ m) p), ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, CharP.cast_eq_zero]
end GlobalTheory
