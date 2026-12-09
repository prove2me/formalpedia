-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.ConcN.share_from_count_rows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T18:40:36.525309+00:00
-- url     : https://prove2.me/submissions/8925ad8d-e988-433b-8a3e-d4eb945917a2

import Definitions.hex_f8.hex_e3.Def_Formalism_LocalToGlobal_GlobalTheory_IrreducibleOfCountSizes
import Definitions.hex_95.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_DominantNumbersEighthOfSharp
import Definitions.hex_b9.hex_dd.Def_Formalism_LocalToGlobal_GlobalTheory_ConcNP
import Theorems.hex_9a.hex_f5.Thm_Formalism_LFunctionChainParameters_SectionsFourToSixTransfer_Model_h6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ConcN
open Formalism Formalism.LFunctionChainParameters Formalism.L2.Col Formalism.L2.GlobalTheoryTheory.FamCol
namespace Formalism.L2.GlobalTheoryTheory.ConcN
theorem _root_.solution : ShareFromCountRows := by
  intro hSF K _ _ _ I C R εC W₁ W₂ hC
  obtain ⟨PP₁, PP₂, D₁, D₂, Dstar, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hC
  exact hSF εC W₁ W₂ PP₁ PP₂ D₁ D₂ _ Dstar _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
end Formalism.L2.GlobalTheoryTheory.ConcN
