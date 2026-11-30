-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.lamCol_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:22:47.221342+00:00
-- url     : https://prove2.me/submissions/36b3030a-deaa-4f6e-b2e0-a916f0bc0469

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_29.hex_b9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SevenLogLeLOfPowerBound
import Theorems.hex_62.hex_46.Thm_Formalism_MainNotions_flipTwoThree_lamCol_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (D : D7) (u : D.what₂.Word) (τ : D.what₂.Tau) (i : ℕ) (hi : i < D.R.k) :
    ∃ z : ℤ, lamCol D u τ i = z := by
  obtain ⟨z, hz⟩ := (D.hcW u τ).u_half ⟨i, hi⟩
  obtain ⟨r, hr⟩ := D.R.k_even
  have hk : (D.R.k : ℚ) = (r : ℚ) + r := by exact_mod_cast hr
  refine ⟨z + 1 - r + i, ?_⟩
  rw [lamCol_eq D u τ i hi, hz, hk]
  push_cast
  ring
end Formalism.MainNotions.flipTwoThree
