-- Prove2me | solution 1 for GlobalTheory.TwistCheck.bilL_injective
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:10:21.011209+00:00
-- url     : https://prove2.me/submissions/af6bead3-5b10-42aa-9e3c-16a94e676cdc

import Theorems.hex_9a.hex_bc.Thm_GlobalTheory_TwistCheck_bilL_mixed
import Mathlib
import Definitions.hex_8b.hex_01.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndFrFix
import Definitions.hex_63.hex_1f.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_BilLActRight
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

theorem solution (G : FGLaw S d) : Function.Injective (bilL G) := by
  intro c c' h
  funext i l
  rw [← GlobalTheory.TwistCheck.bilL_mixed G c, h,
    GlobalTheory.TwistCheck.bilL_mixed]
