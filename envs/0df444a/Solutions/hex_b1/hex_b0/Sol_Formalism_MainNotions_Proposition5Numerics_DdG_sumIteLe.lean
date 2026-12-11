-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.DdG.sumIteLe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:53:41.30465+00:00
-- url     : https://prove2.me/submissions/950cad18-a204-442b-aa14-1682a2add14c

import Definitions.hex_c3.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_RestValBdG
import Definitions.hex_70.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.Proposition5Numerics.DdG
namespace Formalism.MainNotions.Proposition5Numerics.DdG
theorem _root_.solution {α β : Type} [Fintype α] (g : α → β) (h : α → ℕ) (b : β) (t0 : α)
    (hu : ∀ t, g t = b → t = t0) : (∑ t, if g t = b then h t else 0) ≤ h t0 := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ t0)]
  have hz : ∑ t ∈ Finset.univ.erase t0, (if g t = b then h t else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    rw [if_neg]
    intro hgt
    exact Finset.ne_of_mem_erase ht (hu t hgt)
  rw [hz, zero_add]
  split_ifs <;> omega
end Formalism.MainNotions.Proposition5Numerics.DdG
