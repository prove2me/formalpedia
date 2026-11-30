-- Prove2me | solution 1 for PositivityTheory.HtPt.Twpair.prime_eq_bot_or_maximal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:47:15.777143+00:00
-- url     : https://prove2.me/submissions/f72a9c4f-c46c-4bfa-984f-a27ff71b038f

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_7d.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderContainsCharacters
import Definitions.hex_f2.hex_16.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwpairAlg
import Theorems.hex_f0.hex_e3.Thm_PositivityTheory_HtPt_Twpair_mem_maximalIdeal_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Twpair
variable {C : Type} [Field C] {v : Valuation C NNReal} {O : Type} [CommRing O] [Algebra O C]
namespace PositivityTheory.HtPt.Twpair
theorem _root_.solution [IsLocalRing O] (hv : v.Integers O) (P : Ideal O) [hP : P.IsPrime] :
    P = ⊥ ∨ P = IsLocalRing.maximalIdeal O := by
  by_cases h : P = ⊥
  · exact Or.inl h
  right
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  refine le_antisymm (IsLocalRing.le_maximalIdeal hP.ne_top) fun y hy => ?_
  rw [mem_maximalIdeal_iff hv] at hy
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (hv.valuation_pos_iff_ne_zero.2 hx0) hy
  have : x ∣ y ^ n := hv.dvd_of_le (by rw [map_pow, map_pow]; exact hn.le)
  exact hP.mem_of_pow_mem n (Ideal.mem_of_dvd P this hx)
end PositivityTheory.HtPt.Twpair
