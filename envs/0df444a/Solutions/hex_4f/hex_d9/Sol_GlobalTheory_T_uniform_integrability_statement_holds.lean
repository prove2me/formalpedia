-- Prove2me | solution 1 for GlobalTheory.T.uniform_integrability_statement_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:08:13.334485+00:00
-- url     : https://prove2.me/submissions/fe6ace04-482c-49ab-aac0-df4b6ab6f49d

import Mathlib
import Definitions.hex_0d.hex_77.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UniformIntegrabilityStatementHolds
import Mathlib
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_4d.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UniformIntegrabilityStatementHoldsStatement
import Theorems.hex_b4.hex_cd.Thm_GlobalTheory_CompanionTheory_Ar_Giv_unifInt_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : UnifIntStatement := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Giv.unifInt_holds | exact GlobalTheory.CompanionTheory.Ar.Giv.unifInt_holds | (intros; apply GlobalTheory.CompanionTheory.Ar.Giv.unifInt_holds <;> assumption)
end _root_.GlobalTheory.T
