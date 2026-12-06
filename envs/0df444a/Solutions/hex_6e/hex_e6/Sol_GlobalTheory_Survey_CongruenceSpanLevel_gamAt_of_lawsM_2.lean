-- Prove2me | solution 2 for GlobalTheory.Survey.CongruenceSpanLevel.gamAt_of_lawsM
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T05:07:21.643317+00:00
-- url     : https://prove2.me/submissions/b3df5297-9c18-48c3-bf94-67b8e12c1f63

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_ArchimedeanGluing
import Definitions.hex_d6.hex_78.Def_Development_AbelianVarietyTheory_Counterexamples_ThetaValuation_CongruenceSpanLevel
import Theorems.hex_7d.hex_11.Thm_GlobalTheory_RunIn_gamAt_of_lawsM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open scoped Matrix
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.CongruenceSpanLevel
open GlobalTheory.RunIn
theorem _root_.solution {D : D7} (T : Core D) (h : LawsM T) : GamAt T := by
  first
  | exact (GlobalTheory.RunIn.gamAt_of_lawsM _ T h)
  | (intros; exact (GlobalTheory.RunIn.gamAt_of_lawsM _ T h))
  | (apply GlobalTheory.RunIn.gamAt_of_lawsM <;> first | assumption | infer_instance)
