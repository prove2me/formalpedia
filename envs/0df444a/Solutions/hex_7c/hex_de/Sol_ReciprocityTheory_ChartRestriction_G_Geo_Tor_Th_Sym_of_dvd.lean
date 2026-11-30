-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.Th.Sym.of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:01:31.807916+00:00
-- url     : https://prove2.me/submissions/5f559c1c-d19f-4805-adb0-a82fe2986bca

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
namespace Th.Sym
theorem _root_.solution {N' : ℕ} (s : g.Sym ν N) (d : N ∣ N') : g.Sym ν N' := ⟨by obtain ⟨r, rfl⟩ := d; rw [pow_mul, s.pow, one_pow], s.sym⟩
end Th.Sym
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
