-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.Th.sym_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:47:16.484227+00:00
-- url     : https://prove2.me/submissions/8c314ad3-c056-4508-89eb-23341efbc4c9

import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_84.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThMonoidFirstComponent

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
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {A U : Type} [CommGroup A] [CommGroup U]
variable {ν ν' : A → U} {N : ℕ} {g h : Th A U}
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace Th
theorem _root_.solution : (1 : Th A U).Sym ν N := ⟨one_pow _, fun y => by show 1 * ν y * 1 = ν (y * 1⁻¹); simp⟩
end Th
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
