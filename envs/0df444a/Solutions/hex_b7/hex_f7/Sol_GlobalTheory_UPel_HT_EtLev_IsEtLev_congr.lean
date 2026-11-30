-- Prove2me | solution 1 for GlobalTheory.UPel.HT.EtLev.IsEtLev.congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T22:40:06.960015+00:00
-- url     : https://prove2.me/submissions/31615010-aa9d-4183-876d-8bd54d7f55de

import Mathlib
import Definitions.hex_26.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtPlace
import Definitions.hex_a4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtLevZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.EtLev
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R] {S : Scheme.{0}}
variable {b : Base D R} {N : ℕ} {s : S ⟶ Sp R} {o : Obj b N s} {w0 : Ideal (𝓞 D.F)} {r : ℕ}
  {lv : D.La → (𝟙_ (Over S) ⟶ o.A)}
namespace GlobalTheory.UPel.HT.EtLev
namespace IsEtLev
theorem _root_.solution (h : IsEtLev o w0 r lv) {x y : D.La} (hxy : x - y ∈ wSub D w0 r) : lv x = lv y := by
  have : x = y + (x - y) := by abel
  rw [this, h.1, h.2.2.1 _ hxy, _root_.mul_one]
end IsEtLev
end GlobalTheory.UPel.HT.EtLev
