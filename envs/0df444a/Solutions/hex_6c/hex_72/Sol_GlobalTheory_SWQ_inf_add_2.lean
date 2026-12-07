-- Prove2me | solution 2 for GlobalTheory.SWQ.inf_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:14:37.343484+00:00
-- url     : https://prove2.me/submissions/eb186288-e5a7-432a-a6ba-35d8bf73d31a

import Mathlib
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_8b.hex_82.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousBdGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.SWQ
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.SWQ
variable {F : Type} [Field F] [NumberField F] {N : ℕ}
theorem solution (u v : Fin N → AF F) : inf (u + v) = inf u + inf v := by 
  first | rfl | exact map_add _ _ _
