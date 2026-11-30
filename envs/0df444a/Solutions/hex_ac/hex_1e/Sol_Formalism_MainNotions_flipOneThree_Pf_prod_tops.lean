-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.prod_tops
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:18:54.846762+00:00
-- url     : https://prove2.me/submissions/beefd0ee-6b2c-4489-90ed-70ba3b5325b8

import Definitions.hex_e3.hex_0e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FinrankTensor
import Definitions.hex_17.hex_a6.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FinrankLetter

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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution {n' : ℕ} (TT : Finset (Fin n')) (f : TT → ℚ) :
    ∏ s : Fin n', (if h : s ∈ TT then f ⟨s, h⟩ else 1) = ∏ s : TT, f s := by
  classical
  have h1 : ∏ s : Fin n', (if h : s ∈ TT then f ⟨s, h⟩ else 1) =
      ∏ s ∈ TT, (if h : s ∈ TT then f ⟨s, h⟩ else 1) := by
    symm
    apply Finset.prod_subset (Finset.subset_univ _)
    intro s _ hs
    rw [dif_neg hs]
  rw [h1, ← Finset.prod_attach, Finset.univ_eq_attach]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [dif_pos s.2]
end Formalism.MainNotions.flipOneThree.Pf
