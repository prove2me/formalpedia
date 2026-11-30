-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.SumCut.LeafChainsSum_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:03:12.321545+00:00
-- url     : https://prove2.me/submissions/f19570a4-eef5-4618-82e6-024aa83b2b4e

import Definitions.hex_1e.hex_24.Def_Development_EtaleCohomology_CohomologicalPurity_LeafSumPf
import Definitions.hex_b5.hex_2c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChainsSumPf
import Theorems.hex_36.hex_16.Thm_LateralTheory_CohomologicalPurity_TubeCut_SumCut_ChainsSumPf_presChains

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut LateralTheory.CohomologicalPurity.TubeCut.SumCut
namespace LateralTheory.CohomologicalPurity.TubeCut.SumCut
theorem _root_.solution : LeafChainsSum := by
  intro R _ A E c ⟨hc⟩
  have := ChainsSumPf.presChains R A
  exact ⟨isColimitCofanMkObjOfIsColimit (chains R) E c.inj hc⟩
end LateralTheory.CohomologicalPurity.TubeCut.SumCut
