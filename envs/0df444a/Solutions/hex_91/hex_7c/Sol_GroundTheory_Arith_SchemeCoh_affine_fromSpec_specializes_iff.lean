-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.affine_fromSpec_specializes_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:58:04.930488+00:00
-- url     : https://prove2.me/submissions/5f870758-ff8b-4896-87a1-4ba54ead65ad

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
variable {U : X.Opens} (hU : IsAffineOpen U)
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (q q' : Spec Γ(X, U)) :
    hU.fromSpec q ⤳ hU.fromSpec q' ↔ q.asIdeal ≤ q'.asIdeal := by
  rw [hU.fromSpec.isOpenEmbedding.isInducing.specializes_iff]
  exact (PrimeSpectrum.le_iff_specializes q q').symm
end GroundTheory.Arith.SchemeCoh
