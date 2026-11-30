-- Prove2me | solution 1 for GlobalTheory.LocM.ExtA.baseCharts_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:10:27.121425+00:00
-- url     : https://prove2.me/submissions/9d742ba0-1309-48d2-b56f-198ae95d22e6

import Mathlib
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_1c.hex_35.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtensionPropertyPi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LocM
open Formalism.BasicNotions Formalism.MainNotions NumberField
variable {D : D7} {r j p : ℕ} {ι : Type}
variable [Finite ι] [Nonempty ι] {L : ι → ModuliIntegralCharts.Loc D r j p} (G : ∀ v, ModuliIntegralCharts.ExtA D (L v))
namespace GlobalTheory.LocM
namespace ExtA
theorem _root_.solution (H : ∀ v, (G v).ChartLiftsThroughSteps) : (ExtA.pi G).ChartLiftsThroughSteps := by
  rintro ⟨v, y⟩ hy N
  obtain ⟨e, φ, h⟩ := H v y hy N
  refine ⟨e, φ, fun b hb => ?_⟩
  cases b with
  | none => exact h none hb
  | some n => exact h (some n) hb
end ExtA
end GlobalTheory.LocM
