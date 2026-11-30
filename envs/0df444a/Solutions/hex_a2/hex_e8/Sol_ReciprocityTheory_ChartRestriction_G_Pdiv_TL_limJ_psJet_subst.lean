-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Pdiv.TL.limJ_psJet_subst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:47:53.449518+00:00
-- url     : https://prove2.me/submissions/34ad2485-26e6-43e2-8706-2ebabe16c531

import Definitions.hex_4d.hex_aa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_TopLimitModules_FmodConst
import Definitions.hex_7a.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_TopLimitModules_LimJMemSmulTop
import Theorems.hex_55.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_TL_limJ_psJet_eq
import Theorems.hex_2c.hex_fb.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_TL_limJ_tt_subst
import Theorems.hex_a3.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_TL_limJ_substJ_mk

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
theorem _root_.solution {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (k : ℕ) (b : Fin 1 × Fin d → PS T n d)
    (hb : ∀ q, constantCoeff (b q) = 0) (φ : Fin d → PS T n d) (hφ : ∀ j, constantCoeff (φ j) = 0)
    (hbφ : ∀ q, b q = φ q.2) (f : PS T 1 d) :
    psJet k (MvPowerSeries.subst b f) = substJ k φ hφ (psJet k f) := by
  rw [limJ_psJet_eq hn hd, limJ_tt_subst k b hb f]
  have e1 : psJet k f = Ideal.Quotient.mk _ (truncTotal (k + 1) f) := by
    rw [limJ_psJet_eq (n := 1) Nat.one_pos hd, MvPowerSeries.truncTotalAlgHom_apply]
  rw [e1, limJ_substJ_mk]
  have hfun : (fun i => truncTotalAlgHom (Fin n × Fin d) T (k + 1) (b i)) =
      fun q => psJet k (φ q.2) := by
    funext q
    rw [hbφ q, limJ_psJet_eq hn hd]
  rw [hfun]
end ReciprocityTheory.ChartRestriction.G.Pdiv.TL
