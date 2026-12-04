-- Prove2me | solution 1 for GlobalTheory.ClsValTest.not_latsOK_even
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:17:35.039203+00:00
-- url     : https://prove2.me/submissions/3288d8eb-1f3c-46e5-a139-9afb93d7a849

import Mathlib
import Definitions.hex_02.hex_09.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_DatEqZero
import Definitions.hex_9c.hex_d7.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_StandardLatticeGoodPlace
import Definitions.hex_d8.hex_3e.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_PowSqEqOneOfKilledBy
import Definitions.hex_59.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_NotLatsOKEven

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj GlobalTheory.Dict GlobalTheory.ClsVal
open scoped Classical
open GlobalTheory GlobalTheory.ClsValTest
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g q0 n : ℕ} {H : Host E} {Dw : Datum H}
  {l : Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.ClsValTest
theorem _root_.solution {M : ℕ} (hM : Even M) {Cl : Type} (k : Cl) (La : Cl → GenLat E n) (Nc : Cl → ℕ) :
    ¬ LatsOK M La Nc := fun h => by
  obtain ⟨-, -, ho, hd, -⟩ := h k
  exact (Nat.not_even_iff_odd.2 ho) (hM.trans_dvd hd)
end GlobalTheory.ClsValTest
