-- Prove2me | solution 1 for GlobalTheory.JumpSets.jd_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:03:23.194105+00:00
-- url     : https://prove2.me/submissions/5a8bcef6-4fdd-4c53-a107-694c175a6fc2

import Mathlib
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_cb.hex_61.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JumpSetDistinctOfRealPlaceFacts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.JumpSets
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.AdmissibleParameterJ
variable {D : D7}
namespace GlobalTheory.JumpSets
theorem _root_.solution {n : ℕ} (f : Fin n → ℚ) (h : ∀ a a' : Fin n, a.1 < a'.1 → f a ≠ f a') :
    Function.Injective f := by
  intro a a' e
  by_contra hne
  have hv : a.1 ≠ a'.1 := fun hv => hne (Fin.ext hv)
  rcases Nat.lt_or_gt_of_ne hv with h1 | h1
  · exact h _ _ h1 e
  · exact h _ _ h1 e.symm
end GlobalTheory.JumpSets
