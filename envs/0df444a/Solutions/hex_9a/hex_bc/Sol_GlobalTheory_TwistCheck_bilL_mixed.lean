-- Prove2me | solution 1 for GlobalTheory.TwistCheck.bilL_mixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:42:09.627192+00:00
-- url     : https://prove2.me/submissions/4aa20b56-d63e-4d06-9141-3b81be21c57e

import Mathlib
import Definitions.hex_8b.hex_01.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndFrFix
import Definitions.hex_63.hex_1f.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_BilLActRight
import Theorems.hex_36.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_cc_ev
import Theorems.hex_30.hex_cb.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_cc_om
import Theorems.hex_25.hex_35.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_czX
import Theorems.hex_37.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_czY
import Theorems.hex_68.hex_7f.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_d_evX
import Theorems.hex_8d.hex_51.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_d_evY
import Theorems.hex_2d.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_pderiv_first_ev_second_point_eq_zero
import Theorems.hex_80.hex_35.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_pderiv_logOf
import Theorems.hex_7c.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_pderiv_second_ev_first_point_eq_zero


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
open GlobalTheory GlobalTheory.TwistCheck
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.TB.LogPf
open Formalism.MainNotions.ModuliIntegralCharts.H1.CIndFrFix
variable {S : Type} [CommRing S] [Algebra ℚ S] {d : ℕ}
namespace GlobalTheory.TwistCheck
theorem _root_.solution (G : FGLaw S d) (cc : Fin d → Fin d → S) (i l : Fin d) :
    constantCoeff (pderiv S ((0 : Fin 2), i) (pderiv S ((1 : Fin 2), l) (bilL G cc))) = cc i l := by
  have hO : ∀ a c, constantCoeff (Om G a c) = if a = c then 1 else 0 := fun a c => by
    have := congrFun (congrFun (cc_om G) a) c
    simpa [Matrix.one_apply] using this
  simp only [bilL, lg, map_sum, Derivation.map_smul, Derivation.leibniz, smul_eq_mul, d_evX, d_evY, pderiv_second_ev_first_point_eq_zero, pderiv_first_ev_second_point_eq_zero,
    pderiv_logOf, mul_zero, add_zero, zero_add, map_add, map_mul, constantCoeff_smul, cc_ev czX, cc_ev czY, hO]
  simp
end GlobalTheory.TwistCheck
