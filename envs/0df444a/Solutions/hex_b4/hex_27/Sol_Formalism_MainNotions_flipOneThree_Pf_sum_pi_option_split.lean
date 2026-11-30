-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.sum_pi_option_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:22:11.09306+00:00
-- url     : https://prove2.me/submissions/729e629c-cc51-457e-a4a8-76030df83f3e

import Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
import Definitions.hex_03.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_SgSegUnique
import Definitions.hex_a9.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LocalHypothesisOfGlobal
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution {α : Type} [Fintype α] [DecidableEq α] (S : Finset ℕ) (h : (α → ℕ) → ℕ → ℝ) :
    ∑ A' ∈ Fintype.piFinset (fun _ : Option α => S), h (fun i => A' (some i)) (A' none) =
      ∑ f ∈ Fintype.piFinset (fun _ : α => S), ∑ x ∈ S, h f x := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun A' => (fun i => A' (some i), A' none)) (fun q => fun o => o.elim q.2 q.1)
    ?_ ?_ ?_ ?_ ?_
  · intro A' hA'
    have := Fintype.mem_piFinset.1 hA'
    exact Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun i => this (some i), this none⟩
  · intro q hq
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hq
    refine Fintype.mem_piFinset.2 fun o => ?_
    cases o with
    | none => exact h2
    | some i => exact Fintype.mem_piFinset.1 h1 i
  · intro A' _
    funext o
    cases o <;> rfl
  · intro q _
    rfl
  · intro A' _
    rfl
end Formalism.MainNotions.flipOneThree.Pf
