-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.ConcN.tied_count_arithmetic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T18:41:43.853848+00:00
-- url     : https://prove2.me/submissions/72f4930f-6b55-4f1e-a548-f99143a2e8c2

import Definitions.hex_f8.hex_e3.Def_Formalism_LocalToGlobal_GlobalTheory_IrreducibleOfCountSizes
import Definitions.hex_95.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_DominantNumbersEighthOfSharp
import Definitions.hex_b9.hex_dd.Def_Formalism_LocalToGlobal_GlobalTheory_ConcNP
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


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
theorem _root_.solution : CompatibleCountArithmetic := by
  intro hB K _ _ _ I C R k _ HH _ _ _ e₁ e₂ εC W₁ W₂ hT
  obtain ⟨h1, h2, h3, hdim, hrk, PP₁, PP₂, Dstar, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hT
  refine ⟨PP₁, PP₂, (Module.finrank k (LinearMap.range e₁) : ℝ), (Module.finrank k (LinearMap.range e₂) : ℝ),
    Dstar, a1, a2, a3, a4, a5, a6, a7, ?_, a9, a10, ?_⟩
  · rw [← hdim]
    exact a8
  · rw [← hrk]
    exact_mod_cast hB k HH e₁ e₂ h1 h2 h3
end Formalism.L2.GlobalTheoryTheory.ConcN
