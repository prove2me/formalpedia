-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V3.stepA_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:31:07.621487+00:00
-- url     : https://prove2.me/submissions/1e82b285-f245-4184-8547-3c1d015d7c18

import Mathlib
import Definitions.hex_61.hex_a5.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_StrictlyAntitoneWeights_GaussianCaseFreeExponents
import Definitions.hex_23.hex_ca.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_StrictlyAntitoneWeights_ConstantCoeffAtReducedPoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TV NumberField MvPowerSeries Formalism.MainNotions.GradedPowerSeriesLemmas
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V3
variable {D : D7} {V : VData D}
variable {l : ℕ} [Fact l.Prime] {e : ℕ} {χ : Chi D} {K : IntermediateField ℚ QbarQ} {g1 : GQ}
variable (V)
namespace Formalism.MainNotions.V.Pf.V3
theorem _root_.solution (h1 : StepPresT V) (h2 : FirstModuleCondition V) (h3 : StepSha V) : StepA V := by
  intro hG l _ e χ K _ g1 dat
  obtain ⟨T⟩ := hG.1.1 l e χ K dat.data g1 dat.norm
  obtain ⟨P, ⟨tie⟩, hD⟩ := h1 hG l e χ K g1 dat T
  exact ⟨P, hD, h2 hG l e χ K g1 dat T P tie hD, h3 hG l e χ K g1 dat T P tie hD⟩
end Formalism.MainNotions.V.Pf.V3
