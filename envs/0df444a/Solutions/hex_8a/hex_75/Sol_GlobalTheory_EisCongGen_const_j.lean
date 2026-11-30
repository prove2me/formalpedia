-- Prove2me | solution 1 for GlobalTheory.EisCongGen.const_j
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:27:20.720339+00:00
-- url     : https://prove2.me/submissions/7d782a4b-587d-472e-9c8c-181e5c3118d7

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_c4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeMulBernoulliMem
import Definitions.hex_3b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntModLevelPrimePowEqAddMul
import Theorems.hex_71.hex_aa.Thm_GlobalTheory_EisCongGen_bernoulli_expansion_lvl
import Theorems.hex_b8.hex_58.Thm_GlobalTheory_EisCongGen_inv_pow_nat_mem
import Theorems.hex_3a.hex_2f.Thm_GlobalTheory_EisCong_binom_first
import Theorems.hex_d8.hex_f2.Thm_GlobalTheory_EisCong_binom_second
import Theorems.hex_35.hex_a3.Thm_GlobalTheory_EisCong_inv_nat_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset GlobalTheory.KummerEisensteinGalois GlobalTheory.EisCong
open GlobalTheory GlobalTheory.EisCongGen
variable {K : Type} [Field K] [CharZero K]
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.EisCongGen
theorem _root_.solution (hp2 : p ≠ 2) {N : ℕ} (hN : 0 < N) (hpN : ¬ p ∣ N) (n m : ℕ) (ζ : K) (a a₂ x s : ℤ)
    (hb : a % ((N * p ^ (n + 1) : ℕ) : ℤ) = N * x + s * (p : ℤ) ^ (n + 1)) :
    ∃ y ∈ pInt p K, (p : K) ^ ((n + 1) * (m + 1)) * const0 (m + 2) (N * p ^ (n + 1)) ζ a a₂ =
      -((x : K) ^ (m + 2) / (((m : K) + 2) * (p : K) ^ (n + 1)) + s * (x : K) ^ (m + 1) / N
        - (x : K) ^ (m + 1) / 2) + (p : K) ^ n * y := by
  have hp : p.Prime := Fact.out
  have hp0 : (p : K) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hN0 : (N : K) ≠ 0 := by exact_mod_cast hN.ne'
  have hm : (m : K) + 2 ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
  set b : ℤ := a % ((N * p ^ (n + 1) : ℕ) : ℤ) with hbdef
  have hbK : (b : K) = (N : K) * x + s * (p : K) ^ (n + 1) := by rw [hb]; push_cast; ring
  have f : frc (N * p ^ (n + 1)) a = (b : ℚ) / ((N : ℚ) * (p : ℚ) ^ (n + 1)) := by
    unfold frc; rw [← hbdef]; push_cast; ring
  obtain ⟨y1, hy1, E1⟩ := bernoulli_expansion_lvl (K := K) hp2 n m N hN b
  obtain ⟨y3, hy3, E3⟩ := binom_second (K := K) hp2 n m (N * x) s
  obtain ⟨y4, E4⟩ := binom_first (K := K) ((p : ℤ) ^ (n + 1)) (m + 1) (N * x) s
  push_cast at E3 E4
  rw [← hbK] at E3 E4
  have h2 : (2 : K)⁻¹ ∈ pInt p K := by
    simpa using inv_nat_mem (K := K) (p := p) (m := 2)
      fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h)
  refine ⟨-(((N : K)⁻¹) ^ (m + 1) * (p * y3 * (N : K)⁻¹ - p * y4 * 2⁻¹ + y1)),
    neg_mem (mul_mem (inv_pow_nat_mem hpN _) (add_mem (sub_mem (mul_mem (mul_mem (natCast_mem _ _) hy3)
      (inv_nat_mem hpN)) (mul_mem (mul_mem (natCast_mem _ _) (intCast_mem _ _)) h2)) hy1)), ?_⟩
  simp only [const0, if_neg (show m + 2 ≠ 1 by omega), f]
  have hZ := (eq_div_iff (pow_ne_zero (m + 1) (mul_ne_zero hN0 (pow_ne_zero (n + 1) hp0)))).2 ((mul_comm _ _).trans E1)
  rw [hZ, E3, E4]
  rw [pow_mul]
  have hQ : (p : K) ^ n ≠ 0 := pow_ne_zero _ hp0
  simp only [pow_succ (p : K) n]
  generalize (p : K) ^ n = Q at hQ ⊢
  rw [inv_pow]
  field_simp
  ring
end GlobalTheory.EisCongGen
