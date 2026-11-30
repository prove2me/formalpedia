-- Prove2me | solution 1 for PositivityTheory.HtPt.Ca.ax_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:58:28.236533+00:00
-- url     : https://prove2.me/submissions/ca33eff9-13f9-4559-8f31-582a121cd7e9

import Definitions.hex_74.hex_fe.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GermCompOneAssocOfConstantCoeffZero
import Definitions.hex_10.hex_27.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Comp1IdentityLeft
import Theorems.hex_0d.hex_39.Thm_PositivityTheory_HtPt_Ca_ZZb
import Theorems.hex_24.hex_34.Thm_P2M_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_coeff_ev_swap__ca766616f6db
import Theorems.hex_b9.hex_46.Thm_PositivityTheory_HtPt_Ca_cechDeRhamTotalCocyclesOne
import Theorems.hex_a1.hex_e5.Thm_PositivityTheory_HtPt_Ca_ev_ev
import Theorems.hex_ec.hex_fd.Thm_PositivityTheory_HtPt_Ca_evalPoints_coordinatePoint
import Theorems.hex_6c.hex_09.Thm_PositivityTheory_HtPt_Ca_evalPoints_zero
import Theorems.hex_1f.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_TB_ChartChgPfTP_ev_ev
import Theorems.hex_c6.hex_7a.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_coeff_ev_zero_left
import Theorems.hex_6b.hex_8d.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_coeff_ev_zero_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ca
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open ReciprocityTheory.ChartRestriction.G.TB.WickVanishing (eXv eZ swE coeff_ev_zero_left coeff_ev_zero_right coeff_ev_swap')
variable {R : Type} [CommRing R] {d : ℕ}
namespace PositivityTheory.HtPt.Ca
theorem _root_.solution {f : PS R 2 d} (hf : AxOne f) {n : ℕ} {a : Pt R n d} (ha : Z a) : ev ![a, 0] f = 1 := by
  have h := ev_ev ZZb (cechDeRhamTotalCocyclesOne ha) f
  rw [hf.2, ev_one] at h
  rw [h]
  congr 1
  funext j
  fin_cases j
  · simp [evalPoints_coordinatePoint (cechDeRhamTotalCocyclesOne ha)]
  · simp [evalPoints_zero (cechDeRhamTotalCocyclesOne ha)]
end PositivityTheory.HtPt.Ca
