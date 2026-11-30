-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.pmaps_pullCongr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:08:47.266401+00:00
-- url     : https://prove2.me/submissions/ec0b01f4-6b84-4c4a-8aed-9b34385facea

import Definitions.hex_0f.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsIsoPairOfEq
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped CategoryTheory.Obj
variable {X X' Y Y' Y'' : Scheme.{0}}
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution {L : LB X} {L' : LB X'} {F F' : X' ⟶ X} (h : F = F') {w : LB.Iso L' (L.pull F)} {K : Type}
    [Fintype K] {φ' : K → (Y' ⟶ X')} {φ : K → (Y ⟶ X)} {ε : K → ℤ} {a : LB.Gen (LB.LinComb L' φ' ε)}
    {t : LB.Gen (LB.LinComb L φ ε)} {e : Y' ⟶ Y} (H : PMaps w φ' φ ε a t e) : PMaps (pullCongr h w) φ' φ ε a t e := by
  subst h
  exact H
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
