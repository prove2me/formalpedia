-- Prove2me | solution 3 for GlobalTheory.Survey.CongruenceSpanLevel.gamAt_of_lawsM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:11:34.66725+00:00
-- url     : https://prove2.me/submissions/852d006b-dadc-4ab6-bc83-a5f24a537e9c

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_ArchimedeanGluing
import Definitions.hex_d6.hex_78.Def_Development_AbelianVarietyTheory_Counterexamples_ThetaValuation_CongruenceSpanLevel
import Theorems.hex_99.hex_f2.Thm_GlobalTheory_Survey_ArchimedeanCompatibility_gam_iff
import Theorems.hex_0c.hex_93.Thm_GlobalTheory_Survey_ArchimedeanCompatibility_gam_of_laws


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
namespace GlobalTheory.Survey.CongruenceSpanLevel
theorem _root_.solution {D : D7} (T : Core D) (h : LawsM T) : GamAt T :=
  (GlobalTheory.Survey.ArchimedeanCompatibility.gam_iff T).1 (GlobalTheory.Survey.ArchimedeanCompatibility.gam_of_laws T h)
end GlobalTheory.Survey.CongruenceSpanLevel
