-- Prove2me | solution 1 for PI.AprimeInfW.cayDensG_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:03:20.836646+00:00
-- url     : https://prove2.me/submissions/b0488271-dd13-4003-a437-61df46be5cdd

import Mathlib
import Definitions.hex_bd.hex_e0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ExpCut
import Definitions.hex_8b.hex_4b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_SumLPresHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory Topology Metric Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
namespace PI.AprimeInfW
theorem _root_.solution (h1 : CayDensEx) (h2 : CayValId) : CayDensG := by
  intro n ε hG
  obtain ⟨r₀, hr₀, f₀, hm, hc, hS⟩ := h1 n ε
  exact ⟨r₀, hr₀, f₀, hm, hc, h2 n ε hG r₀ hr₀ f₀ hm hc hS, hS⟩
end PI.AprimeInfW
