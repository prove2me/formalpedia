-- Prove2me | solution 1 for Formalism.BasicNotions.Host.sum_small_log_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:07:16.716397+00:00
-- url     : https://prove2.me/submissions/c39f0959-cec0-47e5-bbd0-2a3cc4ef79a1

import Mathlib
import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_b2.hex_5c.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_BadPrimes
import Theorems.hex_1a.hex_37.Thm_Formalism_BasicNotions_Host_log_n_le_two_log_rdE
import Theorems.hex_14.hex_26.Thm_Formalism_HC_HostRaw_mem_small_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Host
variable {R : Ranks} (H : Host R)
namespace Formalism.BasicNotions.Host
theorem _root_.solution : ∑ p ∈ H.small, Real.log p ≤ 4 * Real.log H.rdE := by
  have hprod : ∏ p ∈ H.small, p ≤ H.QS := Nat.le_of_dvd H.QS_pos (Nat.prod_primeFactors_dvd _)
  have hpos : ∀ p ∈ H.small, (0 : ℝ) < p := fun p hp => by
    have hp' := ((H.mem_small_iff).1 hp).1.pos
    exact_mod_cast hp'
  rw [← Real.log_prod (s := H.small) (f := fun p : ℕ => (p : ℝ)) (fun p hp => (hpos p hp).ne')]
  have hP : (0 : ℝ) < ∏ p ∈ H.small, (p : ℝ) := Finset.prod_pos hpos
  calc Real.log (∏ p ∈ H.small, (p : ℝ)) ≤ Real.log ((R.n : ℝ) ^ 2) := by
        apply Real.log_le_log hP
        have h' : (∏ p ∈ H.small, p : ℕ) ≤ R.n ^ 2 := hprod.trans H.QS_le
        have h'' := (Nat.cast_le (α := ℝ)).2 h'
        push_cast at h''
        exact h''
    _ = 2 * Real.log R.n := by
        rw [Real.log_pow]
        push_cast
        ring
    _ ≤ 4 * Real.log H.rdE := by
        have h6 := log_n_le_two_log_rdE H
        linarith
end Formalism.BasicNotions.Host
