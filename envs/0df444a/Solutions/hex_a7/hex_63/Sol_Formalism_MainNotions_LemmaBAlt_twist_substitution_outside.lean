-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.twist_substitution_outside
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:13:11.810849+00:00
-- url     : https://prove2.me/submissions/469bdcbc-d85d-4f9a-b2b9-aa86e5172e34

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
import Theorems.hex_de.hex_ef.Thm_Formalism_MainNotions_LemmaBAlt_twist_substitution_eq_action
import Theorems.hex_b8.hex_8c.Thm_Formalism_MainNotions_LemmaBAlt_twisted_action_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
open Formalism.MainNotions.G.GLWeightTheory
variable {N n : ℕ} (LL : Letters (Fin N)) (S : Set (Fin N)) (jj : Fin n)
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution {l : Fin N} (hl : l ∉ S) (m : Fin n) : twistSub (R := ℤ) LL S jj (X (l, m)) = X (l, m) := by
  rw [twist_substitution_eq_action, twisted_action_X, if_neg hl]
end Formalism.MainNotions.LemmaBAlt
