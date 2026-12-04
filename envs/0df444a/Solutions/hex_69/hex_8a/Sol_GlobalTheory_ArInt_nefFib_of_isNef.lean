-- Prove2me | solution 1 for GlobalTheory.ArInt.nefFib_of_isNef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:36:22.638482+00:00
-- url     : https://prove2.me/submissions/015e7e89-146a-4d26-bd27-f4a2dd08bea2

import Mathlib
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt
variable {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k} {ι : Type} [Fintype ι]
namespace GlobalTheory.ArInt
theorem _root_.solution {L : HermLB p} {D : ℕ} (h : L.IsNef D) : NefFib L := h.vertical
end GlobalTheory.ArInt
