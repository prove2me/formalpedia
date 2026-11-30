-- Prove2me | solution 1 for Formalism.BasicNotions.padicValNat_minkM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:52:16.572528+00:00
-- url     : https://prove2.me/submissions/591b8f17-94a3-42dd-8d2e-296d7c200e46

import Definitions.hex_d9.hex_08.Def_Formalism_LocalRingCardinality_DataMink
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_0d.hex_76.Def_Formalism_FlagUnipotentLattices_CardSubmodulesAndLinearEquivBounds
import Definitions.hex_57.hex_ac.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_MinkowskiNumberDvdFactorial
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Theorems.hex_c6.hex_a9.Thm_Formalism_BasicNotions_padicValNat_prod_primes
import Theorems.hex_0c.hex_66.Thm_Formalism_BasicNotions_minkowskiExp_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions
open Formalism.HermitianLatticeCounting.S6 (minkowskiM minkowskiExp)
namespace Formalism.BasicNotions
theorem _root_.solution (n p : ℕ) (hp : p.Prime) :
    padicValNat p (minkM n) = ∑ i ∈ Finset.range (n + 1), n / (p ^ i * (p - 1)) := by
  have h := padicValNat_prod_primes p hp ((Finset.range (n + 2)).filter Nat.Prime)
    (fun q hq => (Finset.mem_filter.1 hq).2) (minkowskiExp n)
  have e : padicValNat p (minkM n) = if p ∈ (Finset.range (n + 2)).filter Nat.Prime then minkowskiExp n p else 0 := h
  rw [e]
  by_cases hm : p ∈ (Finset.range (n + 2)).filter Nat.Prime
  · rw [if_pos hm]; rfl
  · rw [if_neg hm]
    have hlt : n + 1 < p := by
      by_contra hc
      exact hm (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hp⟩)
    exact (minkowskiExp_eq_zero hlt).symm
end Formalism.BasicNotions
