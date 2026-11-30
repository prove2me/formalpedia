-- Prove2me | solution 1 for GlobalTheory.SplitDP.th_mul_aug
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:26:54.880066+00:00
-- url     : https://prove2.me/submissions/caae6421-5045-4bcf-941d-0d76d220fc3b

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_12.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedPowersOfCompOnGeneratorsStatement
import Definitions.hex_49.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedPowersSplitAugmentationExtension
import Theorems.hex_0c.hex_0e.Thm_GlobalTheory_SplitDP_sub_mem_aug
import Theorems.hex_61.hex_5c.Thm_GlobalTheory_SplitDP_mem_ext_iff
import Theorems.hex_f2.hex_c1.Thm_GlobalTheory_SplitDP_th_of_mem
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SplitDP
open Finset
variable {B : Type} [CommRing B] {J : Ideal B} {P : Type} [CommRing P] [Algebra B P]
  {𝔞 : Ideal P}
variable {δ : DividedPowers J} {ε : P →ₐ[B] B} {η : DividedPowers 𝔞}
namespace GlobalTheory.SplitDP
theorem _root_.solution (h𝔞 : ∀ p, p ∈ 𝔞 ↔ ε p = 0) (n : ℕ) {q : P} (hq : q ∈ 𝔞) (x : P)
    (hx : x ∈ J.map (algebraMap B P) ⊔ 𝔞) :
    th δ ε η n (q * x) = q ^ n * th δ ε η n x := by
  have hu := (mem_ext_iff h𝔞 x).1 hx
  have hr := sub_mem_aug h𝔞 x
  rw [th_of_mem h𝔞 (Ideal.mul_mem_right x 𝔞 hq)]
  have e : q * x = algebraMap B P (ε x) * q + q * (x - algebraMap B P (ε x)) := by ring
  rw [e, η.dpow_add (Ideal.mul_mem_left _ _ hq) (Ideal.mul_mem_left _ _ hr), th, mul_sum]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hp
  have hk : algebraMap B P (ε x) ^ p.1 * η.dpow p.1 q = algebraMap B P (δ.dpow p.1 (ε x)) * q ^ p.1 := by
    rw [← η.factorial_mul_dpow_eq_pow hq, ← map_pow, ← δ.factorial_mul_dpow_eq_pow hu, map_mul, map_natCast]
    ring
  rw [η.dpow_mul hq, η.dpow_mul hr, ← mul_assoc, hk, ← hp, pow_add]
  ring
end GlobalTheory.SplitDP
