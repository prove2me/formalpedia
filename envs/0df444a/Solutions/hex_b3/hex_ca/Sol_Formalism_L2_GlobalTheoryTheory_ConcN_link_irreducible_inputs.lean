-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.ConcN.link_irreducible_inputs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T06:07:38.688357+00:00
-- url     : https://prove2.me/submissions/e5af5c34-f0d4-46da-baa1-0adff2a49172

import Definitions.hex_f8.hex_e3.Def_Formalism_LocalToGlobal_GlobalTheory_IrreducibleOfCountSizes
import Definitions.hex_95.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_DominantNumbersEighthOfSharp
import Definitions.hex_b9.hex_dd.Def_Formalism_LocalToGlobal_GlobalTheory_ConcNP
import Theorems.hex_99.hex_7d.Thm_Formalism_L2_GlobalTheoryTheory_ConcN_link_irreducible_tied
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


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
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.L2.GlobalTheoryTheory.ConcN
theorem _root_.solution : LinkIrreducibleInputs := by
  intro hSF hBRU hV7 eps Cs c he he1 hc Fm k _ HH _ _ _ e₁ e₂ PP hIn
  obtain ⟨x0, hx0⟩ := hIn
  refine link_irreducible_tied hSF hBRU hV7 eps Cs c he he1 hc Fm k HH e₁ e₂ ⟨x0, fun x hx i => ?_⟩
  obtain ⟨⟨h1, h2, h12, hall, hbad⟩, ⟨h0, hlt, Dstar, hD, hA, hc1, hc2⟩, hW, hS⟩ := hx0 x hx i
  exact ⟨hS, h1, h2, h12, hall, hbad, PP x i 0, PP x i 1, Dstar, h0, hlt, hD, (hW 0).1, (hW 0).2, (hW 1).1,
    (hW 1).2, hA, hc1, hc2⟩
end Formalism.L2.GlobalTheoryTheory.ConcN
