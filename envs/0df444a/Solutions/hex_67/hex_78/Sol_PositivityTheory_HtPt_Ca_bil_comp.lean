-- Prove2me | solution 1 for PositivityTheory.HtPt.Ca.bil_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T05:34:12.658198+00:00
-- url     : https://prove2.me/submissions/4a3af89b-94a0-4e18-9746-f97aea554715

import Definitions.hex_74.hex_fe.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GermCompOneAssocOfConstantCoeffZero
import Definitions.hex_10.hex_27.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Comp1IdentityLeft
import Theorems.hex_c9.hex_7f.Thm_PositivityTheory_HtPt_Ca_bil_dd
import Theorems.hex_7b.hex_5e.Thm_PositivityTheory_HtPt_Ca_cc_d_ax
import Theorems.hex_24.hex_34.Thm_P2M_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_coeff_ev_swap__ca766616f6db
import Theorems.hex_11.hex_a1.Thm_PositivityTheory_HtPt_Ca_Z_comp1
import Theorems.hex_c3.hex_4c.Thm_PositivityTheory_HtPt_Ca_Z_pt
import Theorems.hex_91.hex_1a.Thm_PositivityTheory_HtPt_Ca_cc_d_comp1_pt
import Theorems.hex_fe.hex_b6.Thm_PositivityTheory_HtPt_Ca_cc_dd_ev
import Theorems.hex_f3.hex_2b.Thm_PositivityTheory_HtPt_Ca_cechDeRhamTotalCocyclesTwo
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
theorem _root_.solution {f : PS R 2 d} (hf : AxOne f) {φ ψ : Pt R 1 d} (hφ : Z φ) (hψ : Z ψ) :
    bil (ev (n := 2) ![comp1 φ (pt R d 0), comp1 ψ (pt R d 1)] f) 1 1 =
      (lin φ 1).transpose * bil f 1 1 * lin ψ 1 := by
  have ha : ZZ (![comp1 φ (pt R d 0), comp1 ψ (pt R d 1)] : Fin 2 → Pt R 2 d) :=
    cechDeRhamTotalCocyclesTwo (Z_comp1 hφ (Z_pt 0)) (Z_comp1 hψ (Z_pt 1))
  ext i j
  rw [bil_dd, cc_dd_ev ha _ _ f (cc_d_ax hf)]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, cc_d_comp1_pt]
  simp [bil_dd, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
end PositivityTheory.HtPt.Ca
