-- Prove2me | solution 1 for PositivityTheory.KB.CentralizerFixed.pb_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:30:55.853372+00:00
-- url     : https://prove2.me/submissions/0f115cc0-505f-41de-abcf-3db3defc8db8

import Definitions.hex_f2.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_TSpan
import Definitions.hex_76.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_AvCongr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.CentralizerFixed
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.CentralizerFixed
theorem _root_.solution {q : ℕ} {g g' : Gp L N} (e : actL g = actL g') (ω : Form (HS L N) q) :
    pb g ω = pb g' ω := by
  unfold pb
  rw [e]
end PositivityTheory.KB.CentralizerFixed
