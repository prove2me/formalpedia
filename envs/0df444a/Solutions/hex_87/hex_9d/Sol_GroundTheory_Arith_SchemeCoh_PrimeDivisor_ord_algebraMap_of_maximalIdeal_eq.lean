-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.PrimeDivisor.ord_algebraMap_of_maximalIdeal_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:36:30.819975+00:00
-- url     : https://prove2.me/submissions/74de10e0-cbb5-41b2-882e-8f73c289c419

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
open GroundTheory.Arith.SchemeCoh.PrimeDivisor
variable [IsIntegral X] [IsLocallyNoetherian X] [IsNormalScheme X]
namespace GroundTheory.Arith.SchemeCoh.PrimeDivisor
theorem _root_.solution (x : PrimeDivisor X) {a : X.presheaf.stalk x.point}
    (ha : IsLocalRing.maximalIdeal (X.presheaf.stalk x.point) = Ideal.span {a}) :
    x.ord (algebraMap _ X.functionField a) = 1 := by
  have := x.isDedekindDomain_stalk
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact x.maximalIdeal_ne_bot (by rw [ha, Ideal.span_singleton_eq_bot])
  simp only [ord, valuation]
  rw [HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_singleton _ ha0 ha]
  simp
end GroundTheory.Arith.SchemeCoh.PrimeDivisor
