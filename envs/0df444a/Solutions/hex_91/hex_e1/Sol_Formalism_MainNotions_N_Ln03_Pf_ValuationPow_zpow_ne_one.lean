-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.ValuationPow.zpow_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:42:34.644799+00:00
-- url     : https://prove2.me/submissions/0d4780b8-f023-4b0b-a70b-102f128bd875

import Mathlib
import Definitions.hex_51.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_VSumPowNonneg
import Theorems.hex_19.hex_ce.Thm_Formalism_MainNotions_N_Ln03_Pf_ValuationPow_pow_ne_one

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
theorem _root_.solution (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) (hvp : v (p : LL) = 1) (u : LL)
    (hu : v (u - 1) = 1) (k : ℤ) (hk : k ≠ 0) : u ^ k ≠ 1 := by
  have hn : 0 < k.natAbs := Int.natAbs_pos.mpr hk
  rcases Int.natAbs_eq k with h | h
  · rw [h, zpow_natCast]
    exact pow_ne_one v p hp hodd hvp u hu _ hn
  · rw [h, zpow_neg, zpow_natCast]
    intro h'
    exact pow_ne_one v p hp hodd hvp u hu _ hn (inv_eq_one.mp h')
end Formalism.MainNotions.N.Ln03.Pf.ValuationPow
