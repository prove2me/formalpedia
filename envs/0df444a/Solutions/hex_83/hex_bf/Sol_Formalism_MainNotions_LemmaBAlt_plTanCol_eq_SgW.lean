-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.plTanCol_eq_SgW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:31:28.747249+00:00
-- url     : https://prove2.me/submissions/bbd01196-1261-4bbf-8c16-b6ac7e5cbd74

import Definitions.hex_ca.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColOKOfPath
import Definitions.hex_b5.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_EqEmptyIffSplit
import Definitions.hex_94.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_WedgeSplitTan
import Theorems.hex_cf.hex_00.Thm_Formalism_MainNotions_LemmaBAlt_SgW_eq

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
open B2
variable {N r K : ℕ} (R : Type) [CommRing R]
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (LL : LiftLetters (Fin N)) (mu : Fin (N + 1) → Fin (r + K) → ℤ) (c : ℤ) (H : ColOK LL mu c)
    (hdom : ∀ i, Dominant (mu i)) (J : Finset (Fin (r + K))) : plTanCol R mu c J = SgW R LL mu c N J := by
  rw [SgW_eq R LL mu c H hdom N le_rfl]; rfl
end Formalism.MainNotions.LemmaBAlt
