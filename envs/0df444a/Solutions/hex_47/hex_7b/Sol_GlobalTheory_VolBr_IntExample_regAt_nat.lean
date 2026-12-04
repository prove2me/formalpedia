-- Prove2me | solution 1 for GlobalTheory.VolBr.IntExample.regAt_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:21:37.856517+00:00
-- url     : https://prove2.me/submissions/97323cd0-95a3-45d9-a5d0-6d6191048acd

import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_69.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CharZeroFunctionField
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.Cartier
open GlobalTheory GlobalTheory.VolBr
variable {k : Type} [CommRing k] {X : Scheme.{0}} [IsIntegral X] {p : X ⟶ Sp k}
open GlobalTheory.VolBr.IntExample
open GlobalTheory.Points GlobalTheory.CechPic
namespace GlobalTheory.VolBr.IntExample
theorem _root_.solution (x : Sp ℤ) (n : ℕ) : RegAt x (n : (Sp ℤ).functionField) :=
  ⟨n, map_natCast _ n⟩
end GlobalTheory.VolBr.IntExample
