-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.height_span_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:36:46.15461+00:00
-- url     : https://prove2.me/submissions/e935899f-485a-4a82-aa52-d677040cf5c0

import Mathlib
import Definitions.hex_a8.hex_d5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisor
import Definitions.hex_0e.hex_4a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorLocal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open CategoryTheory AlgebraicGeometry IsDedekindDomain TopologicalSpace Topology
universe u
variable {X : Scheme.{u}}
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] {π : R}
    (hπ : Prime π) : (Ideal.span {π}).height = 1 := by
  have hprime : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
  apply le_antisymm
  · apply Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {π})
    rw [Ideal.minimalPrimes_eq_subsingleton_self]
    rfl
  · rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot,
      Ideal.span_singleton_eq_bot]
    exact hπ.ne_zero
end GroundTheory.Arith.SchemeCoh
