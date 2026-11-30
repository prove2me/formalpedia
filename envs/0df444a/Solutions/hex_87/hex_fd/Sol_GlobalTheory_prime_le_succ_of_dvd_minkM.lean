-- Prove2me | solution 1 for GlobalTheory.prime_le_succ_of_dvd_minkM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:04:21.060366+00:00
-- url     : https://prove2.me/submissions/8b3d616f-8c52-48d1-a2ee-7a1a9ccd3838

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_d9.hex_08.Def_Formalism_LocalRingCardinality_DataMink
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_a3.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrimeLeSuccOfDvdMinkM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ n p : ℕ, p.Prime → p ∣ minkM n → p ≤ n + 1 := by
  intro n p hp h
  unfold minkM Formalism.HermitianLatticeCounting.S6.minkowskiM at h
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finset_prod_iff hp.prime _).1 h
  rw [Finset.mem_filter, Finset.mem_range] at hq
  have h1 : p = q := (Nat.prime_dvd_prime_iff_eq hp hq.2).1 (hp.dvd_of_dvd_pow hpq)
  omega
end GlobalTheory
