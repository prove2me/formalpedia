-- Prove2me | solution 3 for GlobalTheory.LeastExponentProbe.phiC_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:07:10.949617+00:00
-- url     : https://prove2.me/submissions/eb6238df-3e00-4e30-b475-8dece3d0447b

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold phiC; try unfold sInf; try unfold vals; first | rfl | simp_all | ring | omega | grind | aesop)
