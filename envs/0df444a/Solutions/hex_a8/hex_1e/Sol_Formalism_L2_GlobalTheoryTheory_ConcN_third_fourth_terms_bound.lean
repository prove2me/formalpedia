-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.ConcN.third_fourth_terms_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T18:41:34.898284+00:00
-- url     : https://prove2.me/submissions/f9b73782-1c94-4a3d-88cf-8f8247b945cb

import Definitions.hex_f8.hex_e3.Def_Formalism_LocalToGlobal_GlobalTheory_IrreducibleOfCountSizes
import Definitions.hex_95.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_DominantNumbersEighthOfSharp
import Definitions.hex_b9.hex_dd.Def_Formalism_LocalToGlobal_GlobalTheory_ConcNP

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
theorem _root_.solution (f m P A B eu : ℝ) (hf0 : 0 ≤ f) (hm0 : 0 ≤ m) (hfP : f ≤ P) (hmP : m ≤ P) (hA0 : 0 ≤ A)
    (hB0 : 0 ≤ B) (hA : A ≤ eu) (hB : B ≤ 2 * P * eu) : 2 * f * m * (A + B) ≤ 2 * (P * P) * (eu + 2 * P * eu) := by
  have hP0 : 0 ≤ P := le_trans hf0 hfP
  have hfm : f * m ≤ P * P := mul_le_mul hfP hmP hm0 hP0
  have hAB : A + B ≤ eu + 2 * P * eu := add_le_add hA hB
  have h3 : f * m * (A + B) ≤ P * P * (eu + 2 * P * eu) :=
    mul_le_mul hfm hAB (add_nonneg hA0 hB0) (mul_nonneg hP0 hP0)
  nlinarith [h3]
end Formalism.L2.GlobalTheoryTheory.ConcN
