-- Prove2me | solution 1 for GlobalTheory.KFinAvg.PeakPoly.continuous_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:45:36.956858+00:00
-- url     : https://prove2.me/submissions/faeae657-b29c-4ac0-9e69-a2e6c328f028

import Definitions.hex_93.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCompactKH
import Definitions.hex_0c.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryRealTraceBumpPowFiniteTranslationStablePo

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.KFinAvg GlobalTheory.KFinAvg.PeakPoly
namespace GlobalTheory.KFinAvg.PeakPoly
theorem _root_.solution (n : ℕ) (d : Option ((Fin n × Fin n) × Bool)) : Continuous (coord n d) := by
  rcases d with _ | ⟨⟨i, j⟩, _ | _⟩
  · exact continuous_const
  · exact continuous_id.matrix_elem i j
  · exact (continuous_id.matrix_elem i j).star
end GlobalTheory.KFinAvg.PeakPoly
