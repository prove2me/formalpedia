-- Prove2me | solution 1 for GroundTheory.PAdicHodge.factorial_mul_logOnePlus_sub_logPoly_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:59:47.631724+00:00
-- url     : https://prove2.me/submissions/21a79e80-16dd-4ac0-8912-395f55acb765

import Mathlib
import Definitions.hex_03.hex_eb.Def_GroundTheory_PAdicHodge_UntiltFrobeniusEquivSymmEpsilonNeOne
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Theorems.hex_17.hex_11.Thm_GroundTheory_PAdicHodge_logOnePlus_sub_sum_mem
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open Ideal WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable {R : Type*} [CommRing R]
variable {B : Type*} [CommRing B] [Algebra ℚ B] {I : Ideal B} [IsAdicComplete I B]
namespace GroundTheory.PAdicHodge
theorem _root_.solution {z : B} (hz : z ∈ I) (k : ℕ) :
    (k.factorial : B) * logOnePlus I z hz - logPoly k z ∈ I ^ k := by
  have h := (I ^ k).mul_mem_left (k.factorial : B) (logOnePlus_sub_sum_mem hz k)
  convert h using 1
  rw [mul_sub, logPoly, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨hi1, hik⟩ := Finset.mem_Ico.1 hi
  rw [← mul_assoc]
  congr 1
  have hdvd : i ∣ k.factorial := Nat.dvd_factorial hi1 hik.le
  have hi0 : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hnat : ((k.factorial / i : ℕ) : ℚ) = (k.factorial : ℚ) / i := Nat.cast_div hdvd hi0
  have hq : ((logPolyCoeff k i : ℤ) : ℚ) = (k.factorial : ℚ) * ((-1) ^ (i + 1) / i) := by
    simp only [logPolyCoeff, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast, hnat]
    ring
  rw [← map_intCast (algebraMap ℚ B), hq, map_mul, map_natCast]
end GroundTheory.PAdicHodge
