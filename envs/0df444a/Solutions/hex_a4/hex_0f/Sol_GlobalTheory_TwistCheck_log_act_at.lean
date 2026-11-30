-- Prove2me | solution 1 for GlobalTheory.TwistCheck.log_act_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T17:04:13.768155+00:00
-- url     : https://prove2.me/submissions/9dd3897f-043c-4b02-bdb4-bdcbaaa32ddd

import Mathlib
import Definitions.hex_8b.hex_01.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndFrFix
import Definitions.hex_63.hex_1f.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_BilLActRight
import Theorems.hex_f9.hex_fd.Thm_GlobalTheory_TwistCheck_log_act
import Theorems.hex_f6.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_cons
import Theorems.hex_d4.hex_60.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_nil
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
import Theorems.hex_ca.hex_d8.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_cc_pt
import Theorems.hex_97.hex_51.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_C
import Theorems.hex_27.hex_f0.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_ev
import Theorems.hex_03.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_mul
import Theorems.hex_e3.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_sum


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
theorem _root_.solution {O : Type} [CommRing O] (G : FGLaw S d) (A : OAct O G) (a : O) (l : Fin 2) (i : Fin d) :
    ev (n := 2) ![comp1 (A.act a) (pt S d l)] (logOf G i) = ∑ j, C (dLin (A.act a) i j) * lg G l j := by
  have hA : CZ (![A.act a] : Fin 1 → Pt S 1 d) := CZ.cons (A.const a) CZ.nil
  have hl : CZ (![pt S (n := 2) d l] : Fin 1 → Pt S 2 d) := CZ.cons (cc_pt l) CZ.nil
  have h := congrArg (ev (n := 2) ![pt S d l]) (log_act G A a i)
  rw [ev_ev hl hA] at h
  simp only [ev_sum hl, ev_mul hl, ev_C hl] at h
  convert h using 2
  · funext j c; fin_cases j; rfl
  · rfl
end GlobalTheory.TwistCheck
