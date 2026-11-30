-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.lam_mid_bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:49:10.441054+00:00
-- url     : https://prove2.me/submissions/b2039642-4f23-455f-adc9-9bb22ccefdc3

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
variable (mm ccl P Q : ℕ) (lam : Fin (mm + 1 + 1) → ℤ) (h0 : lam 0 = (P : ℤ) + ccl)
  (hl : lam (Fin.last (mm + 1)) = -((Q : ℤ) + ccl))
  (hmid : ∀ i : Fin (mm + 1 + 1), 0 < i.val → i.val < mm + 1 → |lam i| ≤ ccl)
include hmid
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (j : Fin mm) : -(ccl : ℤ) ≤ lam (midI mm j) ∧ lam (midI mm j) ≤ ccl := by
  have hv := midI_val mm j
  have h2 := j.isLt
  exact abs_le.mp (hmid _ (by omega) (by omega))
end Formalism.MainNotions.flipOneThree.Pf
