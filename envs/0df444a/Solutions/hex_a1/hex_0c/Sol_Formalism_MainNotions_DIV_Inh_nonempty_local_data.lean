-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.nonempty_local_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:50:43.843747+00:00
-- url     : https://prove2.me/submissions/9484a582-d3b0-41a1-8ca1-7275ea27b0d9

import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_6a.hex_9c.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_LiftErrorLocal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions
namespace Formalism.MainNotions.DIV.Inh
theorem _root_.solution (D : D7) (nch : NChoice D) (h66 : ∀ (N : ℕ) (i : Fin 2), Nonempty (ModuliIntegralCharts.Loc D N N (D.host.g i)))
    (h : CoreHyp D nch) : Nonempty (LiftErrorLocal.Loc D nch) := by
  obtain ⟨C⟩ := (h : Nonempty (Core D nch))
  exact ⟨locOfCore C fun N i => (h66 N i).some⟩
end Formalism.MainNotions.DIV.Inh
