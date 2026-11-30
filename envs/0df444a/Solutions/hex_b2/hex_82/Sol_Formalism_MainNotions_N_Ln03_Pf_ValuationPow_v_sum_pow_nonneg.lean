-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.ValuationPow.v_sum_pow_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:25:32.54081+00:00
-- url     : https://prove2.me/submissions/d1ea765f-93a2-41f1-b054-295e459e10e1

import Mathlib
import Definitions.hex_51.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_VSumPowNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.N.Ln03.Pf.ValuationPow
open Finset
variable {LL : Type} [Field LL] (v : AddValuation LL (WithTop ℚ))
private theorem val_pow_nonneg_of_nonneg (w : LL) (hw : (0 : WithTop ℚ) ≤ v w) (j : ℕ) :
    (0 : WithTop ℚ) ≤ v (w ^ j) := by
  induction j with
  | zero => simp
  | succ n ih => rw [pow_succ, AddValuation.map_mul]; exact add_nonneg ih hw
end Formalism.MainNotions.N.Ln03.Pf.ValuationPow
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf Formalism.MainNotions.N.Ln03.Pf.ValuationPow
open Finset
variable {LL : Type} [Field LL] (v : AddValuation LL (WithTop ℚ))
namespace Formalism.MainNotions.N.Ln03.Pf.ValuationPow
theorem _root_.solution (w : LL) (hw : (0 : WithTop ℚ) ≤ v w) (i : ℕ) :
    (0 : WithTop ℚ) ≤ v (∑ j ∈ range i, w ^ j) := by
  induction i with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact le_trans (le_min ih (val_pow_nonneg_of_nonneg v w hw n)) (AddValuation.map_add v _ _)
end Formalism.MainNotions.N.Ln03.Pf.ValuationPow
