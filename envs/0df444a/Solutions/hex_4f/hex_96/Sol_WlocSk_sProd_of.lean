-- Prove2me | solution 1 for WlocSk.sProd_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:25:58.683988+00:00
-- url     : https://prove2.me/submissions/d3e19622-92a6-4ead-ac10-61d3c95b77be

import Definitions.hex_09.hex_fd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_HaarWN
import Definitions.hex_76.hex_f5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_SubgroupHypothesisHolds
import Definitions.hex_9b.hex_70.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_ProductDecompositionHolds
import Theorems.hex_cb.hex_95.Thm_WlocSk_HM_sprod_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology
open scoped ENNReal NNReal Pointwise
open WlocSk
namespace WlocSk
theorem _root_.solution (hG : SGrp) : SProd := by
  intro k r z c u v b H _ _ _ σ Vp _ _ _ π w μG μS ν μW μN hyp
  obtain ⟨hset, -, -, -, -, hS, -, hW, hN, hWf, hNc⟩ := hyp
  obtain ⟨-, -, hz, hT, -⟩ := hset
  have hconj := (hG k r z c hz hT).2.2.2.2
  exact HM.sprod_main z hz hT (fun h hh m hm => (hconj h hh m hm).1) μW μN μS hW hN hNc hS
end WlocSk
