-- Prove2me | solution 1 for GlobalTheory.GaugeDiv.dd_zero_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T01:21:30.967224+00:00
-- url     : https://prove2.me/submissions/57fe644e-3589-4e7f-8f77-cf44569ea2d2

import Mathlib
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_d9.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CanonGaugeDmonOfHLIntegral
import Definitions.hex_90.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_CoeffSingleLawAdd
import Definitions.hex_c6.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ThirdPointDerivativeAtZeroSeriesMemIntegral
import Theorems.hex_f3.hex_0a.Thm_GlobalTheory_GaugeDiv_thirdPointDerivativeAtZeroSeries_mem_integral
import Theorems.hex_96.hex_75.Thm_GlobalTheory_GaugeDiv_thirdPointDerivativeAtZeroSeries_add_sub
import Theorems.hex_a1.hex_93.Thm_GlobalTheory_GaugeDiv_thirdPointDerivativeAtZeroSeries_twoPointLift
import Theorems.hex_6e.hex_ed.Thm_GlobalTheory_GaugeDiv_thirdPointDerivativeAtZeroSeries_addOf_left
import Theorems.hex_ba.hex_37.Thm_GlobalTheory_GaugeInt_IP_gp
import Theorems.hex_cc.hex_81.Thm_GlobalTheory_GaugeInt_di_ev
import Theorems.hex_9c.hex_8a.Thm_GlobalTheory_GaugeInt_ev_defL
import Theorems.hex_90.hex_c1.Thm_GlobalTheory_GaugeInt_ip3
import Theorems.hex_27.hex_67.Thm_GlobalTheory_GaugeInt_ip_pt
import Theorems.hex_83.hex_e3.Thm_GlobalTheory_GaugeInt_ip_up
import Theorems.hex_d6.hex_1b.Thm_GlobalTheory_QuadDeriv_dz_left
import Theorems.hex_61.hex_fd.Thm_GlobalTheory_QuadDeriv_ev_C
import Theorems.hex_9b.hex_a4.Thm_GlobalTheory_QuadDeriv_ev_sum
import Theorems.hex_02.hex_4c.Thm_GlobalTheory_QuadDeriv_formalComp_zero_left_point
import Theorems.hex_f6.hex_14.Thm_GlobalTheory_QuadDeriv_formalSubst_single_of_formalSubst_two
import Theorems.hex_c9.hex_de.Thm_P2M_GlobalTheory_QuadDeriv_constantCoeff_up_eq_zero__83ee02ec8fbc
import Theorems.hex_b0.hex_d4.Thm_P2M_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gp_zero__bb72846b09b6
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gp_pt
import Theorems.hex_f8.hex_7b.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_comp1_pt
import Theorems.hex_13.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_ev_mul
import Theorems.hex_5e.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_single_point_zero_constant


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
open GlobalTheory.QuadDeriv GlobalTheory.GaugeInt
open GlobalTheory GlobalTheory.GaugeDiv
variable {R k : Type} [CommRing R] [CommRing k] {φ : R →+* k} {d : ℕ}
namespace GlobalTheory.GaugeDiv
theorem _root_.solution {F : Pt k 2 d} (iF : IP φ F) (hU : evP (n := 1) ![pt k d 0, 0] F = pt k d 0)
    (g : PS k 2 d) (hl : DI φ (defL F g)) {u : Fin d → k} (hu : ∀ i, u i ∈ φ.range) :
    DD F 0 u g - ev (n := 2) ![pt k d 1] (al u g) ∈ IntS φ 2 d := by
  have p0 : GP (pt k (n := 2) d 0) := gp_pt 0
  have p1 : GP (pt k (n := 2) d 1) := gp_pt 1
  have h := neg_mem (thirdPointDerivativeAtZeroSeries_mem_integral hu (di_ev (ip3 (ip_up (ip_pt 0)) (ip_pt 2) (ip_up (ip_pt 1))) hl))
  rw [ev_defL F iF.gp g _ _ _ (constantCoeff_up_eq_zero₂ p0) (gp_pt 2) (constantCoeff_up_eq_zero₂ p1), thirdPointDerivativeAtZeroSeries_add_sub, thirdPointDerivativeAtZeroSeries_twoPointLift,
    thirdPointDerivativeAtZeroSeries_addOf_left iF.gp hU, zero_add, neg_sub] at h
  convert h using 2
  rw [al, dz3, ev_sum _ (single_point_zero_constant p1)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dz_left g _ p1, gt_ev_mul _ (single_point_zero_constant p1), ev_C, formalSubst_single_of_formalSubst_two _ p1 _ _ gp_zero₂ (gp_pt 0),
    gt_comp1_pt _ p1, formalComp_zero_left_point _ p1]
end GlobalTheory.GaugeDiv
