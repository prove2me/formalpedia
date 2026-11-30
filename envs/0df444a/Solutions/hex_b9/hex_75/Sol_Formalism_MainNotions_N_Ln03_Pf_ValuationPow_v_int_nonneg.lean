-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.ValuationPow.v_int_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:33:58.534656+00:00
-- url     : https://prove2.me/submissions/67a1653c-34a5-4a29-9ee7-930b135a6548

import Mathlib
import Definitions.hex_51.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_VSumPowNonneg
import Theorems.hex_ed.hex_dc.Thm_Formalism_MainNotions_N_Ln03_Pf_ValuationPow_v_nat_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf Formalism.MainNotions.N.Ln03.Pf.ValuationPow
open Finset
variable {LL : Type} [Field LL] (v : AddValuation LL (WithTop ℚ))
namespace Formalism.MainNotions.N.Ln03.Pf.ValuationPow
theorem _root_.solution (a : ℤ) : (0 : WithTop ℚ) ≤ v (a : LL) := by
  cases a with
  | ofNat n => simpa using v_nat_nonneg v n
  | negSucc n =>
    first
    | (rw [Int.cast_negSucc, AddValuation.map_neg]; exact v_nat_nonneg v (n + 1))
    | simpa [Int.cast_negSucc] using v_nat_nonneg v (n + 1)
end Formalism.MainNotions.N.Ln03.Pf.ValuationPow
