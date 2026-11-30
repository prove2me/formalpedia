-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.TB.LogPf.logOf_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:43:19.806274+00:00
-- url     : https://prove2.me/submissions/1419b267-70f8-49d3-8a6e-999ec6f12023

import Definitions.hex_cb.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_LogClosed
import Definitions.hex_63.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_LogPoinc
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_11.hex_8f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_PderivSecondEvFirstPointEqZero
import Theorems.hex_8d.hex_51.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_d_evY
import Theorems.hex_68.hex_7f.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_d_evX
import Theorems.hex_2d.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_pderiv_first_ev_second_point_eq_zero
import Theorems.hex_7c.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_pderiv_second_ev_first_point_eq_zero
import Theorems.hex_80.hex_35.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_pderiv_logOf
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
import Theorems.hex_36.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_cc_ev
import Theorems.hex_ee.hex_1c.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_constantCoeff_prim
import Theorems.hex_6e.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_czFF
import Theorems.hex_25.hex_35.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_czX
import Theorems.hex_37.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_czY
import Theorems.hex_e8.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_d_evF
import Theorems.hex_f9.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_eq_C_of_pderiv_zero
import Theorems.hex_51.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_om_P
import Theorems.hex_9d.hex_d6.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_om_Q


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
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.TB.LogPf
variable {k : Type} [CommRing k] {d : ℕ} (G : FGLaw k d)
variable [Algebra ℚ k]
namespace ReciprocityTheory.ChartRestriction.G.TB.LogPf
theorem _root_.solution (i : Fin d) :
    ev (n := 2) ![G.F] (logOf G i) = ev (n := 2) ![pt k d 0] (logOf G i) + ev (n := 2) ![pt k d 1] (logOf G i) := by
  rw [← sub_eq_zero]
  set g := ev (n := 2) ![G.F] (logOf G i) - (ev (n := 2) ![pt k d 0] (logOf G i) + ev (n := 2) ![pt k d 1] (logOf G i))
  have hd : ∀ v, pderiv k v g = 0 := by
    rintro ⟨j, c⟩
    fin_cases j
    · simp only [Fin.zero_eta]
      simp only [g, map_sub, map_add, d_evF, pderiv_logOf, pderiv_first_ev_second_point_eq_zero, d_evX]
      rw [om_P G i c]; ring
    · simp only [Fin.mk_one]
      simp only [g, map_sub, map_add, d_evF, pderiv_logOf, pderiv_second_ev_first_point_eq_zero, d_evY]
      have := om_Q G i c
      simp only [Ar] at this
      rw [this]; ring
  have hc : constantCoeff g = 0 := by
    simp only [g, map_sub, map_add, cc_ev (czFF G), cc_ev czX, cc_ev czY, logOf, constantCoeff_prim]
    ring
  rw [eq_C_of_pderiv_zero hd, hc, map_zero]
end ReciprocityTheory.ChartRestriction.G.TB.LogPf
