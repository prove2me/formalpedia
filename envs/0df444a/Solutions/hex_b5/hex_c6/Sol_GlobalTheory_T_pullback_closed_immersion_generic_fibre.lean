-- Prove2me | solution 1 for GlobalTheory.T.pullback_closed_immersion_generic_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:38:11.776247+00:00
-- url     : https://prove2.me/submissions/cbb05bdb-b5a9-419d-a329-6c39c6e7a4ce

import Mathlib
import Definitions.hex_14.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackClosedImmersionGenericFibre
import Mathlib
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GenericExistsUniqueOActOfIsGrpPullback
import Definitions.hex_33.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackClosedImmersionGenericFibreStatement
import Theorems.hex_e0.hex_c1.Thm_GlobalTheory_isClosedImmersion_pullback_map_of_genericPoint


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {W U : Scheme.{0}} [IsIntegral W] {j : U ⟶ W}, GlobalTheory.IsGenericPointHom j → ∀ {A B : Over W} (u : A ⟶ B) {A' B' : Over U} {a : A'.left ⟶ A.left} {b : B'.left ⟶ B.left} (v : A' ⟶ B'), IsPullback a A'.hom A.hom j → IsPullback b B'.hom B.hom j → v.left ≫ b = a ≫ u.left → IsClosedImmersion v.left → ∀ (k : Type) [Field k] (g : Sp k ⟶ W), g (IsLocalRing.closedPoint k) = genericPoint W → IsClosedImmersion ((Over.pullback g).map u).left := by
  first | exact @GlobalTheory.isClosedImmersion_pullback_map_of_genericPoint | exact GlobalTheory.isClosedImmersion_pullback_map_of_genericPoint | (intros; apply GlobalTheory.isClosedImmersion_pullback_map_of_genericPoint <;> assumption)
end _root_.GlobalTheory.T
