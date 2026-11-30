-- Prove2me | solution 1 for CompanionTheory.RgExh.Dec.decay_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T15:55:31.72554+00:00
-- url     : https://prove2.me/submissions/334ec987-2c1e-41d0-996d-92c8b3f67792

import Definitions.hex_df.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_KeepsMul
import Definitions.hex_ca.hex_de.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_DecayOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.RgExh CompanionTheory.RgExh.Dec
open CompanionTheory.RgExh
namespace CompanionTheory.RgExh.Dec
theorem _root_.solution (hS : Start) (hJ : Labels) (hL : Back) : StepChar → Decay := by
  intro hSC n
  obtain ⟨B, hB⟩ := hJ hSC n
  exact ⟨B, fun ε H _ _ _ σ D E hK χ ss hU _ hL2 hC hG hF => hL hSC n ε H σ D E hK χ ss hU hL2 hC fun A μ hA hμ =>
    hB ε H σ D E hK χ ss hU hC hG hF A μ hA hμ (fun u ξ => hS n ε H σ D E hK hU hL2 A μ hA hμ u (ξ : H))⟩
end CompanionTheory.RgExh.Dec
