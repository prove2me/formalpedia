-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.ProjSpace.map_mul_pow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:20:22.753752+00:00
-- url     : https://prove2.me/submissions/f1ff6648-f838-4147-9731-692a396ce9e5

import Mathlib
import Definitions.hex_ce.hex_02.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjHom
import Definitions.hex_74.hex_0e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveSpaceChart
import Definitions.hex_c7.hex_10.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjSpaceHom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open AlgebraicGeometry CategoryTheory Limits Opposite HomogeneousLocalization
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
universe u
noncomputable section
open GroundTheory.Arith.SchemeCoh.ProjSpace
attribute [local instance] MvPolynomial.gradedAlgebra
open MvPolynomial
variable {A : Type u} [CommRing A] {n : ℕ}
namespace GroundTheory.Arith.SchemeCoh.ProjSpace
theorem _root_.solution {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {u v w : R} (t : ℕ)
    (h : u * v ^ t = w) : φ u * φ v ^ t = φ w := by
  rw [← map_pow, ← map_mul, h]
end GroundTheory.Arith.SchemeCoh.ProjSpace
