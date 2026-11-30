-- Prove2me | solution 1 for GlobalTheory.GoodTransfer.ExtIn.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:16:44.972456+00:00
-- url     : https://prove2.me/submissions/81d3fc1d-5c77-45d3-b507-c9ec0e2bc2e3

import Mathlib
import Definitions.hex_37.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BddGood
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExtIn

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
open GlobalTheory GlobalTheory.GoodTransfer
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
namespace GlobalTheory.GoodTransfer
namespace ExtIn
theorem _root_.solution {Y : Model Xo c β} {S S' : Set Y.X} (h : S ⊆ S') {T : CDVR} {io : c.F →+* T.Fr}
    {x : Sp T.Fr ⟶ Xo.X} (hx : ExtIn Y S T io x) : ExtIn Y S' T io x := by
  obtain ⟨y', z, h1, h2, h3, h4⟩ := hx
  exact ⟨y', z, h1, h2, h3, h4.trans h⟩
end ExtIn
end GlobalTheory.GoodTransfer
