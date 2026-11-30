-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Pdiv.TL.limJ_psJet_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:50:08.229376+00:00
-- url     : https://prove2.me/submissions/09382963-1473-4455-b521-67c3ebd42124

import Definitions.hex_4d.hex_aa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_TopLimitModules_FmodConst
import Definitions.hex_7a.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_TopLimitModules_LimJMemSmulTop
import Theorems.hex_55.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_TL_limJ_psJet_eq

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
open MvPowerSeries
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Pdiv.TL
variable {T : Type} [CommRing T]
namespace ReciprocityTheory.ChartRestriction.G.Pdiv.TL
theorem _root_.solution {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (k : ℕ) (f g : PS T n d) :
    psJet k (f * g) = psJet k f * psJet k g := by
  rw [limJ_psJet_eq hn hd, limJ_psJet_eq hn hd, limJ_psJet_eq hn hd, map_mul]
end ReciprocityTheory.ChartRestriction.G.Pdiv.TL
