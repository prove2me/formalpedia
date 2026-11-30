-- Prove2me | solution 1 for Formalism.BasicNotions.Host.card_gt_le_card_sdiff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:53:18.23236+00:00
-- url     : https://prove2.me/submissions/91aa3fa3-1a69-46b3-9c33-f1309c3f8353

import Mathlib
import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_b2.hex_5c.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_BadPrimes
import Theorems.hex_66.hex_20.Thm_Formalism_BasicNotions_Host_card_small_gt_le_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Host
variable {R : Ranks} (H : Host R)
namespace Formalism.BasicNotions.Host
theorem _root_.solution (S : Finset ℕ) {B : ℝ} (hB : (R.n : ℝ) ≤ B) :
    (S.filter fun p : ℕ => B < (p : ℝ)).card ≤ (S \ H.small).card + 1 := by
  calc (S.filter fun p : ℕ => B < (p : ℝ)).card
      ≤ ((S \ H.small) ∪ H.small.filter fun p : ℕ => B < (p : ℝ)).card := by
        apply Finset.card_le_card
        intro p hp
        rw [Finset.mem_filter] at hp
        by_cases hs : p ∈ H.small
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hs, hp.2⟩)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hp.1, hs⟩)
    _ ≤ (S \ H.small).card + (H.small.filter fun p : ℕ => B < (p : ℝ)).card :=
        Finset.card_union_le _ _
    _ ≤ (S \ H.small).card + 1 := by
        have h1 := card_small_gt_le_one H hB
        omega
end Formalism.BasicNotions.Host
