-- Prove2me | solution 2 for GlobalTheory.LeastExponentProbe.phiC_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:10:45.459275+00:00
-- url     : https://prove2.me/submissions/a4fe164a-87a9-4adb-af35-73943fc5fc80

import Mathlib
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_38.hex_df.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_TraceFormDualSystem
import Definitions.hex_64.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FunctionalValuesNonempty
import Definitions.hex_47.hex_82.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_PhiCOfNoIntegralForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.ModuliIntegralCharts
open GlobalTheory.LeastExponentCompare
open scoped Pointwise
open GlobalTheory GlobalTheory.LeastExponentProbe
variable {E : Type} [Field E] [NumberField E] {cj : E → E}
variable {Y : Type} [AddCommGroup Y] [Module (𝓞 E) Y]
theorem solution (b : SymB cj Y) : phiC cj b = sInf (vals b) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
