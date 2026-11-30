-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_PSymplGcd_of_gcd_ne_zero_6e1d1ea73b66
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T04:46:10.732953+00:00
-- url     : https://prove2.me/submissions/4b0cb863-c7c9-41f0-9f29-d81873c293d3

import Mathlib
import Definitions.hex_61.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsSympl
import Definitions.hex_ef.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PSymplGcd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open GroundTheory.Heights₂.Heights.PSymplGcd
namespace GroundTheory.Heights₂.Heights.PSymplGcd
theorem _root_.solution (a b : ℤ) (hc : (Int.gcd a b : ℤ) ≠ 0) :
    ∃ c a' b' x y : ℤ, a = c * a' ∧ b = c * b' ∧ x * a' + y * b' = 1 := by
  obtain ⟨a', ha'⟩ := Int.gcd_dvd_left a b
  obtain ⟨b', hb'⟩ := Int.gcd_dvd_right a b
  refine ⟨(Int.gcd a b : ℤ), a', b', Int.gcdA a b, Int.gcdB a b, ha', hb', ?_⟩
  have h := Int.gcd_eq_gcd_ab a b
  apply mul_left_cancel₀ hc
  linear_combination (-Int.gcdA a b) * ha' - Int.gcdB a b * hb' - h
end GroundTheory.Heights₂.Heights.PSymplGcd
