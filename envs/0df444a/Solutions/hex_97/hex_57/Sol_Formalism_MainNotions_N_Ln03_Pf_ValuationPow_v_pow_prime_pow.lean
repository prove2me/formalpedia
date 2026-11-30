-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.ValuationPow.v_pow_prime_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:00:50.032105+00:00
-- url     : https://prove2.me/submissions/4e662e31-3360-4c64-99d3-0e4e6eaa0ef2

import Mathlib
import Definitions.hex_51.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_VSumPowNonneg
import Theorems.hex_5d.hex_45.Thm_Formalism_MainNotions_N_Ln03_Pf_ValuationPow_v_pow_prime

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
theorem _root_.solution (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) (hvp : v (p : LL) = 1) (w : LL) (c : ℚ)
    (hc : 1 ≤ c) (hw : v (w - 1) = (c : WithTop ℚ)) (a : ℕ) :
    v (w ^ (p ^ a) - 1) = ((c + a : ℚ) : WithTop ℚ) := by
  induction a with
  | zero => simp [hw]
  | succ n ih =>
    have hpow : w ^ (p ^ (n + 1)) = (w ^ (p ^ n)) ^ p := by
      first
      | rw [pow_succ, pow_mul]
      | rw [← pow_mul, ← pow_succ]
    have h1 : 1 ≤ v (w ^ (p ^ n) - 1) := by
      rw [ih]
      first
      | (rw [← WithTop.coe_one, WithTop.coe_le_coe]
         have h0 : (0 : ℚ) ≤ n := Nat.cast_nonneg n
         linarith)
      | (have h0 : (0 : ℚ) ≤ n := Nat.cast_nonneg n
         exact_mod_cast (by linarith : (1 : ℚ) ≤ c + n))
    rw [hpow, v_pow_prime v p hp hodd hvp (w ^ (p ^ n)) h1, ih]
    have e' : (c + ((n + 1 : ℕ) : ℚ)) = (c + n) + 1 := by push_cast; ring
    rw [e']
    first
    | rfl
    | (rw [WithTop.coe_add (c + n) 1, WithTop.coe_one])
    | norm_cast
end Formalism.MainNotions.N.Ln03.Pf.ValuationPow
