-- Prove2me | solution 1 for Formalism.BasicNotions.Host.card_small_gt_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:41:29.128313+00:00
-- url     : https://prove2.me/submissions/dacdd03a-dcfe-4458-9804-d22aa72cfd0f

import Mathlib
import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_b2.hex_5c.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_BadPrimes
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
theorem _root_.solution {B : ℝ} (hB : (R.n : ℝ) ≤ B) : (H.small.filter fun p : ℕ => B < (p : ℝ)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro p hp p' hp'
  rw [Finset.mem_filter, H.mem_small_iff] at hp hp'
  by_contra hne
  have hpn : R.n < p := by exact_mod_cast hB.trans_lt hp.2
  have hpn' : R.n < p' := by exact_mod_cast hB.trans_lt hp'.2
  have hdvd : p * p' ∣ H.QS :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hp.1.1 hp'.1.1).2 hne) hp.1.2 hp'.1.2
  have hle := Nat.le_of_dvd H.QS_pos hdvd
  have hq := H.QS_le
  have hm : R.n * R.n < p * p' := Nat.mul_lt_mul'' hpn hpn'
  rw [sq] at hq
  linarith
end Formalism.BasicNotions.Host
