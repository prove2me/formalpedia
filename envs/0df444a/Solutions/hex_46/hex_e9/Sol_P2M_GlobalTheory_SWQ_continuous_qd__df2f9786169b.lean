-- Prove2me | solution 1 for P2M_GlobalTheory_SWQ_continuous_qd__df2f9786169b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:41:16.231597+00:00
-- url     : https://prove2.me/submissions/f9ee93cd-7c06-44c9-8c10-d526307ae37f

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
noncomputable section
open GlobalTheory GlobalTheory.SWQ
namespace GlobalTheory.SWQ
theorem _root_.solution {F : Type} [Field F] [NumberField F] {N : ℕ} (a : Fin N → F) :
    Continuous (qd (AF F) a) := by
  unfold qd; fun_prop
end GlobalTheory.SWQ
