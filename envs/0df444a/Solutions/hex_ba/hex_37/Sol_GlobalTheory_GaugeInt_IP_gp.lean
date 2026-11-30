-- Prove2me | solution 1 for GlobalTheory.GaugeInt.IP.gp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T00:01:17.866066+00:00
-- url     : https://prove2.me/submissions/1e02ea82-3709-4398-8e1a-d78df335856e

import Mathlib
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_a3.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FormalSecondPointDerivativeSecondCoordinate
import Definitions.hex_d9.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CanonGaugeDmonOfHLIntegral
import Theorems.hex_d7.hex_4a.Thm_GlobalTheory_QuadDeriv_constantCoeff_mapP_eq_zero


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
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
open GlobalTheory.QuadDeriv
open GlobalTheory GlobalTheory.GaugeInt
variable {R k : Type} [CommRing R] [CommRing k] (φ : R →+* k) {d : ℕ}
variable {φ}
namespace GlobalTheory.GaugeInt
namespace IP
theorem _root_.solution {n : ℕ} {a : Pt k n d} (h : IP φ a) : GP a := by
  obtain ⟨a', h1, rfl⟩ := h
  exact constantCoeff_mapP_eq_zero φ a' h1
end IP
end GlobalTheory.GaugeInt
