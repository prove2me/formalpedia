-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.fin_cases3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:50:10.366151+00:00
-- url     : https://prove2.me/submissions/bff41887-3127-48c2-9c7c-215aa2b81f6e

import Definitions.hex_13.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CoeffSumMonomialLinear
import Definitions.hex_de.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_MemInvariantSectionsIffIntegral
import Definitions.hex_75.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_NuOfLoZero
import Theorems.hex_38.hex_0b.Thm_Formalism_MainNotions_flipOneThree_Pf_midI_val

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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (r : ℕ) (t : Fin (r + 1 + 1)) : t = 0 ∨ t = Fin.last (r + 1) ∨ ∃ j, t = midI r j := by
  by_cases h0 : t.val = 0
  · left; exact Fin.ext h0
  · by_cases h1 : t.val = r + 1
    · right; left; exact Fin.ext h1
    · right; right
      have := t.isLt
      refine ⟨⟨t.val - 1, by omega⟩, Fin.ext ?_⟩
      rw [midI_val]
      show t.val = t.val - 1 + 1
      omega
end Formalism.MainNotions.flipOneThree.Pf
