-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Pdiv.TL.limJ_psJet_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:35:45.551392+00:00
-- url     : https://prove2.me/submissions/a3eac07e-8c7f-4110-be2b-b1dc6c698969

import Definitions.hex_4d.hex_aa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_TopLimitModules_FmodConst
import Definitions.hex_7a.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_TopLimitModules_LimJMemSmulTop
import Theorems.hex_58.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_TL_limJ_mk_eq_iff
import Theorems.hex_38.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_TL_limJ_lt_box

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
theorem _root_.solution {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (k : ℕ) (f : PS T n d) :
    psJet k f = truncTotalAlgHom (Fin n × Fin d) T (k + 1) f := by
  rw [MvPowerSeries.truncTotalAlgHom_apply]
  refine (limJ_mk_eq_iff k _ _).mpr fun x hx => ?_
  classical
  rw [MvPowerSeries.coeff_truncTotal _ hx, MvPowerSeries.coeff_trunc,
    if_pos (limJ_lt_box (⟨0, hn⟩, ⟨0, hd⟩) k x hx)]
end ReciprocityTheory.ChartRestriction.G.Pdiv.TL
