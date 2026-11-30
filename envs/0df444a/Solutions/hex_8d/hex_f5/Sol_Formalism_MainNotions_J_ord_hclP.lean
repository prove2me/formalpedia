-- Prove2me | solution 1 for Formalism.MainNotions.J.ord_hclP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:56:47.935886+00:00
-- url     : https://prove2.me/submissions/ad45a2cf-c9fe-4992-9071-393f15df2f40

import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b8.hex_0e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SecondPropositionEveryLocalisation
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_eb.hex_1e.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLc
import Theorems.hex_22.hex_47.Thm_Formalism_MainNotions_UnusedSlot33_SlopeTestRemainingChoices_ordH_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.GlobalTheoryTheory
namespace Formalism.MainNotions.J
theorem _root_.solution (e l : ℕ) (hl : l.Prime) (h2 : l ≠ 2) :
    orderOf (LocalQuadraticParts.hclP e l) = ordH (hOf e l) := by
  rw [← Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices.ordH_eq]
  congr 1
  unfold LocalQuadraticParts.hclP hOf
  have hc2 : l.Coprime 2 := (Nat.coprime_primes hl Nat.prime_two).2 h2
  have hc : l.Coprime (2 ^ (e + 2)) := Nat.Coprime.pow_right _ hc2
  rw [dif_pos hc, dif_pos hc2]
end Formalism.MainNotions.J
