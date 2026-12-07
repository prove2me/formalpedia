-- Prove2me | solution 2 for GlobalTheory.MinkowskiTate.lev_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:21:22.452782+00:00
-- url     : https://prove2.me/submissions/dbe9930c-6e00-40d0-b57c-d6db5851ba5e

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_1e.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOneOfFiniteOrderOfTrivialModSqTateModule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
open GlobalTheory GlobalTheory.MinkowskiTate
variable {l : ℕ} {M : Type} [CommGroup M]
theorem solution (t : Tate l M) (n m : ℕ) : (n • t).lev m = t.lev m ^ n := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | (ext; simp) | simp | simp_all | ring | omega | tauto
