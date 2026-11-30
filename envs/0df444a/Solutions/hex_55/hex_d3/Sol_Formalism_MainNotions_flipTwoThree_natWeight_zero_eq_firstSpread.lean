-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.natWeight_zero_eq_firstSpread
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:45:18.418057+00:00
-- url     : https://prove2.me/submissions/a962cd47-df4c-4287-ae02-86e9d29d9902

import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Definitions.hex_af.hex_81.Def_Formalism_GradedWeylDivisibility_StatementB
import Definitions.hex_f2.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_SlopeMaxOpenOfHookTwoLeV
import Theorems.hex_80.hex_39.Thm_Formalism_MainNotions_flipTwoThree_natWeight_eq_lamCol_sub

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
open Formalism.BasicNotions NumberField
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (D : D7) (u : D.what₂.Word) (τ : D.what₂.Tau) :
    (((((D.fm u).lam 0 τ).natW ⟨0, rank_zero_pos D⟩ : ℕ)) : ℝ) = firstColumnSpread D u τ := by
  rw [natWeight_eq_lamCol_sub]
  rfl
end Formalism.MainNotions.flipTwoThree
