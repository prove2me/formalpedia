-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.ValuationPow.v_pow_sub_one_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:36:07.674929+00:00
-- url     : https://prove2.me/submissions/a2bde189-35dd-4557-9922-9da038bb6778

import Mathlib
import Definitions.hex_51.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_VSumPowNonneg
import Theorems.hex_b2.hex_82.Thm_Formalism_MainNotions_N_Ln03_Pf_ValuationPow_v_sum_pow_nonneg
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
private theorem pow_sub_one_eq_sub_one_mul_geom_sum (w : LL) (n : ℕ) :
    w ^ n - 1 = (w - 1) * ∑ j ∈ Finset.range n, w ^ j := by
  first
  | exact (mul_geom_sum w n).symm
  | (rw [mul_comm]; exact (geom_sum_mul w n).symm)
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
    v (w - 1) ≤ v (w ^ i - 1) := by
  rw [pow_sub_one_eq_sub_one_mul_geom_sum w i, AddValuation.map_mul]
  exact le_add_of_nonneg_right (v_sum_pow_nonneg v w hw i)
end Formalism.MainNotions.N.Ln03.Pf.ValuationPow
