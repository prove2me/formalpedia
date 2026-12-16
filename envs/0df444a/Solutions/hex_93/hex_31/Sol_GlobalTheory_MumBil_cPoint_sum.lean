-- Prove2me | solution 1 for GlobalTheory.MumBil.cPoint_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:20:28.78474+00:00
-- url     : https://prove2.me/submissions/06ee016a-e388-4c77-ba3e-5c294214ccd3

import Mathlib
import Definitions.hex_91.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinProdIsGen
import Definitions.hex_e7.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordLambdaBilinearIntegralCombinations

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.MumBil
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R}
namespace GlobalTheory.MumBil
theorem _root_.solution (T : Over (Spec (CommRingCat.of R))) {κ : Type} (s : Finset κ) (f : κ → D.X) :
    DVR.cP D T (∑ k ∈ s, f k) = ∏ k ∈ s, DVR.cP D T (f k) :=
  congrArg Additive.toMul (map_sum (cPm T) f s)
end GlobalTheory.MumBil
