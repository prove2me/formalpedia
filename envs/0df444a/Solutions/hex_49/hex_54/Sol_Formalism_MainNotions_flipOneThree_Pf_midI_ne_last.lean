-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.midI_ne_last
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:50:11.319779+00:00
-- url     : https://prove2.me/submissions/b291301e-7320-44ea-8a06-67de96c2e284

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
theorem _root_.solution (r : ℕ) (j : Fin r) : midI r j ≠ Fin.last (r + 1) := by
  intro h
  have := congrArg Fin.val h
  rw [midI_val, Fin.val_last] at this
  have := j.isLt
  omega
end Formalism.MainNotions.flipOneThree.Pf
