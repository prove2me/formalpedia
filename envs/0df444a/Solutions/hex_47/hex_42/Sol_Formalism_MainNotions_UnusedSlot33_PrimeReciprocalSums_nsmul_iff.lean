-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot33.PrimeReciprocalSums.nsmul_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:09:24.133717+00:00
-- url     : https://prove2.me/submissions/ca78bfea-32b3-4d7a-b097-c8b44b5ffb87

import Mathlib
import Definitions.hex_b8.hex_0e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SecondPropositionEveryLocalisation
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.UnusedSlot33
open Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.TwoAdicCyclotomicDecomposition
open Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices
namespace PrimeReciprocalSums
private theorem exists_addOrderOf_eq_two_pow_of_zmod_two_pow (e : ℕ) (x : ZMod (2 ^ e)) : ∃ k ≤ e, addOrderOf x = 2 ^ k := by
  have h : addOrderOf x ∣ 2 ^ e := by
    apply addOrderOf_dvd_of_nsmul_eq_zero
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  exact (Nat.dvd_prime_pow Nat.prime_two).mp h
end PrimeReciprocalSums
open PrimeReciprocalSums
end Formalism.MainNotions.UnusedSlot33
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot33
open Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.TwoAdicCyclotomicDecomposition
open Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices
open Formalism.MainNotions.UnusedSlot33.PrimeReciprocalSums
namespace Formalism.MainNotions.UnusedSlot33.PrimeReciprocalSums
theorem _root_.solution (e l j : ℕ) (hl : Nat.Coprime l 2) :
    (2 ^ j : ℕ) • hOf e l = 0 ↔ ordH (hOf e l) ≤ 2 ^ j := by
  obtain ⟨k, -, hk'⟩ := exists_addOrderOf_eq_two_pow_of_zmod_two_pow e (hOf e l)
  unfold ordH
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero, hk', Nat.pow_dvd_pow_iff_le_right (by norm_num),
    Nat.pow_le_pow_iff_right (by norm_num)]
end Formalism.MainNotions.UnusedSlot33.PrimeReciprocalSums
