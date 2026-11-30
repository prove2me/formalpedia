-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerResume.self_lt_two_mul_rpow_of_three_four_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:43:25.488095+00:00
-- url     : https://prove2.me/submissions/bd9ba7f8-f204-4e7c-8fb3-4935aec02442

import Definitions.hex_aa.hex_87.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_InfimalLocality
import Definitions.hex_c4.hex_d5.Def_V7_Proofs_Stage5AboveTwoLowerS5AFinalRepair_OriginFrechet
import Definitions.hex_44.hex_49.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Calculus
import Definitions.hex_dd.hex_6d.Def_V7_Proofs_Stage5AboveTwoLowerResume_InfimalAttainment

set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLowerResume
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLower
namespace V7.Stage5AboveTwoLowerResume
theorem _root_.solution {t a : ℝ}
    (ht : 3 / 4 < t) (ht1 : t ≤ 1) (ha : 0 ≤ a) (ha3 : a < 3) :
    t < 2 * t ^ a := by
  have ht0 : 0 < t := by linarith
  have hcubic : t ^ (3 : ℝ) ≤ t ^ a :=
    Real.rpow_le_rpow_of_exponent_ge' ht0.le ht1 ha ha3.le
  have hthree : t ^ (3 : ℝ) = t ^ (3 : ℕ) := by
    norm_num [Real.rpow_natCast]
  rw [hthree] at hcubic
  have htSq : 9 / 16 < t ^ (2 : ℕ) := by nlinarith
  have hpoly : t < 2 * t ^ (3 : ℕ) := by
    rw [pow_succ]
    nlinarith
  nlinarith
end V7.Stage5AboveTwoLowerResume
