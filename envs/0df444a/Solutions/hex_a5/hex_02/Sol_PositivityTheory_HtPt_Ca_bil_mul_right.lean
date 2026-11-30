-- Prove2me | solution 1 for PositivityTheory.HtPt.Ca.bil_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:26:51.374207+00:00
-- url     : https://prove2.me/submissions/571c4810-0383-4dfc-a92a-5304725a0fff

import Definitions.hex_74.hex_fe.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GermCompOneAssocOfConstantCoeffZero
import Definitions.hex_10.hex_27.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Comp1IdentityLeft
import Theorems.hex_13.hex_1d.Thm_PositivityTheory_HtPt_Ca_ZZs
import Theorems.hex_d4.hex_d2.Thm_PositivityTheory_HtPt_Ca_bil_swap
import Theorems.hex_82.hex_d3.Thm_PositivityTheory_HtPt_Ca_axOne_swap
import Theorems.hex_07.hex_4c.Thm_PositivityTheory_HtPt_Ca_bil_mul_left
import Theorems.hex_24.hex_34.Thm_P2M_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_coeff_ev_swap__ca766616f6db
import Theorems.hex_96.hex_18.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Germ_ev_mul
import Theorems.hex_3a.hex_7b.Thm_ReciprocityTheory_ChartRestriction_G_TB_ChartChgPfTP_ev_mul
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
theorem _root_.solution {f g : PS R 2 d} (hf : AxOne f) (hg : AxOne g) (n : ℕ) :
    bil (f * g) 1 n = bil f 1 n + bil g 1 n := by
  have key : ∀ h : PS R 2 d, bil h 1 n = (bil (ev (n := 2) ![pt R d 1, pt R d 0] h) n 1).transpose := by
    intro h
    rw [bil_swap, Matrix.transpose_transpose]
  rw [key (f * g), key f, key g, ev_mul _ ZZs, bil_mul_left (axOne_swap hf) (axOne_swap hg),
    Matrix.transpose_add]
end PositivityTheory.HtPt.Ca
