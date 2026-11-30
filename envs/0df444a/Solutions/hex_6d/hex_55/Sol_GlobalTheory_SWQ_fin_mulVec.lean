-- Prove2me | solution 1 for GlobalTheory.SWQ.fin_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:58:56.701001+00:00
-- url     : https://prove2.me/submissions/7db709b9-ea49-4e5c-b386-bc404b626b74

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
theorem _root_.solution {F : Type} [Field F] [NumberField F] {N : ℕ} (M : Matrix (Fin N) (Fin N) (AF F))
    (v : Fin N → AF F) : fin (M.mulVec v) = (M.map (sndA F).toRingHom).mulVec (fin v) := by
  funext l
  exact RingHom.map_mulVec (sndA F).toRingHom M v l
end GlobalTheory.SWQ
