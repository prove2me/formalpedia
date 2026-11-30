-- Prove2me | solution 1 for Erdos274.Step4Criterion.step4Crit_of_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:33:27.944255+00:00
-- url     : https://prove2.me/submissions/a9d4302f-63a5-4e9d-879e-f1c5e73cb8c2

module
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Mathlib.Tactic.NormNum.Prime
public import Definitions.hex_a0.hex_50.Def_Erdos274_KnownCases_Solvable_Step4Criterion
public import Theorems.hex_03.hex_9c.Thm_Erdos274_Step4Criterion_mertensProd_wheel
public import Theorems.hex_9e.hex_bc.Thm_Erdos274_Step4Criterion_piBelow_eight
public import Theorems.hex_2c.hex_d4.Thm_Erdos274_Step4Criterion_exists_cube_bracket
public import Theorems.hex_32.hex_cd.Thm_Erdos274_Step4Criterion_sum_Ico_inv_cube_le
public import Theorems.hex_89.hex_9b.Thm_Erdos274_PrimeOrder_piBelow_nonneg
public import Theorems.hex_97.hex_9b.Thm_Erdos274_PrimeOrder_primesBelow_mono
public import Theorems.hex_d1.hex_0b.Thm_Erdos274_PrimeOrder_rangeBound3_def
public import Theorems.hex_52.hex_8b.Thm_Erdos274_PrimeOrder_sOrd_le_rangeBound3
public import Theorems.hex_d9.hex_00.Thm_Erdos274_PrimeOrder_sOrd_nonneg
public import Theorems.hex_73.hex_a7.Thm_Erdos274_mertensProd_le_of_subset


set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.Step4Criterion
open Finset PrimeOrder
namespace Erdos274.Step4Criterion
theorem _root_.solution {p : ℕ} (hp : p.Prime) (hge : 256 ≤ p) : step4Crit p := by
  obtain ⟨t, htp, hpt⟩ := exists_cube_bracket p
  have ht6 : 6 ≤ t := by
    by_contra h
    have h216 : (t + 1) ^ 3 ≤ 216 :=
      calc (t + 1) ^ 3 ≤ 6 ^ 3 := Nat.pow_le_pow_left (by omega) 3
        _ = 216 := by norm_num
    exact absurd (lt_of_lt_of_le hpt h216) (by omega)
  set T : ℚ := (t : ℚ) with hTdef
  have hT6 : (6 : ℚ) ≤ T := by rw [hTdef]; exact_mod_cast ht6
  have hT0 : 0 < T := by linarith
  have hT2 : 0 < T ^ 2 := pow_pos hT0 2
  have htp' : T ^ 3 ≤ (p : ℚ) := by rw [hTdef]; exact_mod_cast htp
  have hpt' : (p : ℚ) < (T + 1) ^ 3 := by rw [hTdef]; exact_mod_cast hpt
  -- the order-free sum, split at `t`
  have hS : sOrd p ≤ T / ((p : ℚ) + 1) + 1 / (2 * T ^ 2) := by
    refine (sOrd_le_rangeBound3 hp (by omega) le_rfl le_rfl).trans ?_
    rw [rangeBound3_def, ← Finset.sum_filter_add_sum_filter_not _ (· ≤ t)]
    gcongr
    · -- at most `t` small primes, each at most `(p+1)⁻¹`
      calc ∑ q ∈ p.primesBelow.filter (· ≤ t), min (((q : ℚ) ^ 3)⁻¹) (((p : ℚ) + 1)⁻¹)
          ≤ ∑ q ∈ p.primesBelow.filter (· ≤ t), ((p : ℚ) + 1)⁻¹ :=
            Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
        _ = (p.primesBelow.filter (· ≤ t)).card * ((p : ℚ) + 1)⁻¹ := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ T * ((p : ℚ) + 1)⁻¹ := by
            gcongr
            have hsub : p.primesBelow.filter (· ≤ t) ⊆ Finset.Icc 1 t := by
              intro q hq
              obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
              have := (Nat.prime_of_mem_primesBelow hq1).one_lt
              exact Finset.mem_Icc.mpr ⟨by omega, hq2⟩
            have hc := (Finset.card_le_card hsub).trans_eq (Nat.card_Icc 1 t)
            have hc' : (p.primesBelow.filter (· ≤ t)).card ≤ t := by omega
            rw [hTdef]
            exact_mod_cast hc'
        _ = T / ((p : ℚ) + 1) := by rw [div_eq_mul_inv]
    · -- the large primes, by the telescoping tail
      calc ∑ q ∈ p.primesBelow.filter (fun q ↦ ¬ q ≤ t),
              min (((q : ℚ) ^ 3)⁻¹) (((p : ℚ) + 1)⁻¹)
          ≤ ∑ q ∈ p.primesBelow.filter (fun q ↦ ¬ q ≤ t), ((q : ℚ) ^ 3)⁻¹ :=
            Finset.sum_le_sum fun _ _ ↦ min_le_left _ _
        _ ≤ ∑ n ∈ Finset.Ico (t + 1) (t + 1 + p), ((n : ℚ) ^ 3)⁻¹ := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by positivity
            intro q hq
            obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
            have := Nat.lt_of_mem_primesBelow hq1
            exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        _ ≤ 1 / (2 * T ^ 2) - 1 / (2 * ((t + p : ℕ) : ℚ) ^ 2) :=
            sum_Ico_inv_cube_le t (by omega) p
        _ ≤ 1 / (2 * T ^ 2) := by
            have : (0 : ℚ) ≤ 1 / (2 * ((t + p : ℕ) : ℚ) ^ 2) := by positivity
            linarith
  -- `S_p + 1/(p−1) ≤ 17/(10t²)`
  set X := sOrd p + 1 / ((p : ℚ) - 1) with hXdef
  have hX : X ≤ 17 / (10 * T ^ 2) := by
    have h63 : 6 * T ^ 2 ≤ T ^ 3 := by
      nlinarith [mul_nonneg (sq_nonneg T) (sub_nonneg.mpr hT6)]
    have e1 : T / ((p : ℚ) + 1) ≤ 1 / T ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) hT2]
      have : T * T ^ 2 = T ^ 3 := by ring
      linarith
    have e2 : 1 / ((p : ℚ) - 1) ≤ 1 / (5 * T ^ 2) := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    have e3 : 17 / (10 * T ^ 2) = 1 / T ^ 2 + 1 / (2 * T ^ 2) + 1 / (5 * T ^ 2) := by
      field_simp
      ring
    rw [e3]
    linarith
  have hX0 : 0 ≤ X := by
    have := sOrd_nonneg p
    have : (0 : ℚ) < (p : ℚ) - 1 := by
      have : (256 : ℚ) ≤ p := by exact_mod_cast hge
      linarith
    positivity
  -- the Mertens product, by the wheel
  set M := p / 6 + 1 with hMdef
  have hM1 : 1 ≤ M := by omega
  have hpM : p ≤ 6 * M + 2 := by omega
  have hc0 : 0 ≤ piBelow 8 ^ 3 := pow_nonneg (piBelow_nonneg 8) 3
  have hA3 : piBelow p ^ 3 ≤ piBelow 8 ^ 3 * (2 * (p : ℚ) + 17) / 17 := by
    have h1 : piBelow p ≤ mertensProd (6 * M + 2).primesBelow :=
      mertensProd_le_of_subset (fun _ hq ↦ Nat.prime_of_mem_primesBelow hq)
        (primesBelow_mono hpM)
    have h2 := mertensProd_wheel M hM1
    have h3 : (12 * (M : ℚ) + 5) ≤ 2 * (p : ℚ) + 17 := by
      have : 12 * M + 5 ≤ 2 * p + 17 := by omega
      exact_mod_cast this
    calc piBelow p ^ 3 ≤ mertensProd (6 * M + 2).primesBelow ^ 3 :=
          pow_le_pow_left₀ (piBelow_nonneg p) h1 3
      _ ≤ piBelow 8 ^ 3 * (12 * M + 5) / 17 := h2
      _ ≤ piBelow 8 ^ 3 * (2 * (p : ℚ) + 17) / 17 := by gcongr
  have hP : piBelow p ^ 3 < (35 / 8) ^ 3 * (529 / 4352) * (T + 1) ^ 3 := by
    rw [piBelow_eight] at hA3
    have hp256 : (256 : ℚ) ≤ p := by exact_mod_cast hge
    calc piBelow p ^ 3 ≤ (35 / 8) ^ 3 * (2 * (p : ℚ) + 17) / 17 := hA3
      _ ≤ (35 / 8) ^ 3 * (529 / 4352) * p := by nlinarith
      _ < (35 / 8) ^ 3 * (529 / 4352) * (T + 1) ^ 3 :=
          mul_lt_mul_of_pos_left hpt' (by norm_num)
  -- `(Π_p·X)³ < 1`
  have hr : (T + 1) / T ^ 2 ≤ 7 / 36 := by
    rw [div_le_div_iff₀ hT2 (by norm_num)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hT6) (by linarith : (0 : ℚ) ≤ 7 * T + 6)]
  have heq : (T + 1) ^ 3 * (17 / (10 * T ^ 2)) ^ 3 = (17 / 10) ^ 3 * ((T + 1) / T ^ 2) ^ 3 := by
    field_simp
  have hcube : (piBelow p * X) ^ 3 < 1 := by
    rw [mul_pow]
    have hX3 : X ^ 3 ≤ (17 / (10 * T ^ 2)) ^ 3 := pow_le_pow_left₀ hX0 hX 3
    have hA0 : 0 ≤ piBelow p ^ 3 := pow_nonneg (piBelow_nonneg p) 3
    have hpos : 0 < (17 / (10 * T ^ 2)) ^ 3 := pow_pos (div_pos (by norm_num) (by positivity)) 3
    calc piBelow p ^ 3 * X ^ 3 ≤ piBelow p ^ 3 * (17 / (10 * T ^ 2)) ^ 3 :=
          mul_le_mul_of_nonneg_left hX3 hA0
      _ < (35 / 8) ^ 3 * (529 / 4352) * (T + 1) ^ 3 * (17 / (10 * T ^ 2)) ^ 3 :=
          mul_lt_mul_of_pos_right hP hpos
      _ = (35 / 8) ^ 3 * (529 / 4352) * ((17 / 10) ^ 3 * ((T + 1) / T ^ 2) ^ 3) := by
          rw [mul_assoc, heq]
      _ ≤ (35 / 8) ^ 3 * (529 / 4352) * ((17 / 10) ^ 3 * (7 / 36) ^ 3) := by
          have : 0 ≤ (T + 1) / T ^ 2 := by positivity
          gcongr
      _ < 1 := by norm_num
  exact lt_of_pow_lt_pow_left₀ 3 zero_le_one (by rwa [one_pow])
end Erdos274.Step4Criterion
