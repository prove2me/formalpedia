-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Pdiv.TL.limJ_tt_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:32:27.397713+00:00
-- url     : https://prove2.me/submissions/7b267980-d86e-476a-8359-4d765e383140

import Definitions.hex_4d.hex_aa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_TopLimitModules_FmodConst
import Definitions.hex_7a.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_TopLimitModules_LimJMemSmulTop
import Theorems.hex_58.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_TL_limJ_mk_eq_iff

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
theorem _root_.solution {σ : Type} [Finite σ] (k : ℕ) (f g : MvPowerSeries σ T) :
    truncTotalAlgHom σ T (k + 1) f = truncTotalAlgHom σ T (k + 1) g ↔
      ∀ x : σ →₀ ℕ, x.degree < k + 1 → coeff x f = coeff x g := by
  rw [MvPowerSeries.truncTotalAlgHom_apply, MvPowerSeries.truncTotalAlgHom_apply]
  refine (limJ_mk_eq_iff k (truncTotal (k + 1) f) (truncTotal (k + 1) g)).trans ?_
  refine forall_congr' fun x => imp_congr_right fun hx => ?_
  rw [MvPowerSeries.coeff_truncTotal _ hx, MvPowerSeries.coeff_truncTotal _ hx]
end ReciprocityTheory.ChartRestriction.G.Pdiv.TL
