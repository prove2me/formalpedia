-- Prove2me | solution 1 for RamanujanNested.limitValNS_eq_self_odd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:08:00.871882+00:00
-- url     : https://prove2.me/submissions/1608e145-9e0d-41f1-8942-ad598f3751f8

module
public import Mathlib
public import Definitions.hex_91.hex_80.Def_RamanujanNested_IdentityChainNthRoot
public import Theorems.hex_3c.hex_8d.Thm_RamanujanNested_limitValNS_le
public import Theorems.hex_7c.hex_5c.Thm_RamanujanNested_deficitS_nonneg
public import Theorems.hex_9e.hex_2a.Thm_RamanujanNested_deficitS_le_ceiling
public import Theorems.hex_b6.hex_cf.Thm_RamanujanNested_deficitS_quadratic_lower_odd
section
namespace RamanujanNested
open Finset
open Filter Topology
private theorem prod_one_sub_ge_one_sub_sum {ι : Type*} [DecidableEq ι] (x : ι → ℝ) :
    ∀ s : Finset ι, (∀ i ∈ s, 0 ≤ x i) → (∀ i ∈ s, x i ≤ 1) →
      1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _ _; simp
  | @insert a s ha ih =>
    intro hx0 hx1
    have hx0' : ∀ i ∈ s, 0 ≤ x i := fun i hi => hx0 i (Finset.mem_insert_of_mem hi)
    have hx1' : ∀ i ∈ s, x i ≤ 1 := fun i hi => hx1 i (Finset.mem_insert_of_mem hi)
    have hxa0 : 0 ≤ x a := hx0 a (Finset.mem_insert_self a s)
    have hxa1 : x a ≤ 1 := hx1 a (Finset.mem_insert_self a s)
    have ihs := ih hx0' hx1'
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hsum_nonneg : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg hx0'
    have key : (1 - x a) * (1 - ∑ i ∈ s, x i) ≤ (1 - x a) * ∏ i ∈ s, (1 - x i) :=
      mul_le_mul_of_nonneg_left ihs (by linarith)
    have expand : (1 - x a) * (1 - ∑ i ∈ s, x i) =
        1 - x a - ∑ i ∈ s, x i + x a * ∑ i ∈ s, x i := by ring
    have hxa_sum_nonneg : 0 ≤ x a * ∑ i ∈ s, x i := mul_nonneg hxa0 hsum_nonneg
    nlinarith [key, expand, hxa_sum_nonneg]
private theorem cube_reciprocal_step {k : ℝ} (hk : 2 ≤ k) :
    2 / k ^ 3 ≤ 1 / (k - 1) ^ 2 - 1 / k ^ 2 := by
  have hk1 : (0 : ℝ) < k - 1 := by linarith
  have hk0 : (0 : ℝ) < k := by linarith
  rw [← sub_nonneg]
  have heq : 1 / (k - 1) ^ 2 - 1 / k ^ 2 - 2 / k ^ 3 =
      (3 * k - 2) / ((k - 1) ^ 2 * k ^ 3) := by
    have hk0' : k ≠ 0 := ne_of_gt hk0
    have hk1' : k - 1 ≠ 0 := ne_of_gt hk1
    field_simp
    ring
  rw [heq]
  apply div_nonneg
  · linarith
  · positivity
private theorem sum_two_over_cube_bound (N₀ : ℝ) (hN₀ : 2 ≤ N₀) :
    ∀ J : ℕ, ∑ i ∈ range J, 2 / (N₀ + (i : ℝ)) ^ 3 ≤ 2 / N₀ ^ 3 + 1 / N₀ ^ 2 := by
  have main : ∀ J : ℕ, ∑ i ∈ range (J + 1), 2 / (N₀ + (i : ℝ)) ^ 3 ≤
      2 / N₀ ^ 3 + 1 / N₀ ^ 2 - 1 / (N₀ + (J : ℝ)) ^ 2 := by
    intro J
    induction J with
    | zero =>
      simp only [zero_add, Finset.sum_range_one, Nat.cast_zero, add_zero]
      linarith
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hmnn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hk : (2 : ℝ) ≤ N₀ + (m : ℝ) + 1 := by linarith
      have hstep := cube_reciprocal_step hk
      have heq1 : N₀ + (m : ℝ) + 1 - 1 = N₀ + (m : ℝ) := by ring
      rw [heq1] at hstep
      have hcastJ : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hcastJ]
      have hassoc : N₀ + ((m : ℝ) + 1) = N₀ + (m : ℝ) + 1 := by ring
      rw [hassoc]
      linarith [ih, hstep]
  intro J
  cases J with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  | succ m =>
    have hm := main m
    have hnn : (0 : ℝ) ≤ 1 / (N₀ + (m : ℝ)) ^ 2 := by positivity
    linarith [hm, hnn]
private theorem prodShrink_ge_half {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) {N₀ : ℝ} (hN₀ : 2 ≤ N₀)
    (j : ℕ) : (1 : ℝ) / 2 ≤ ∏ i ∈ range j, shrinkFactor n (N₀ + (i : ℝ)) := by
  have hn3 : 3 ≤ n := by obtain ⟨k, hk⟩ := hodd; omega
  have hprod_eq : ∏ i ∈ range j, shrinkFactor n (N₀ + (i : ℝ)) =
      ∏ i ∈ range j, (1 - 2 / ((N₀ + (i : ℝ)) ^ n + 1)) := by
    apply Finset.prod_congr rfl
    intro i _
    rfl
  have hy0 : ∀ i ∈ range j, (0 : ℝ) ≤ 2 / ((N₀ + (i : ℝ)) ^ n + 1) := by
    intro i _; positivity
  have hy1 : ∀ i ∈ range j, 2 / ((N₀ + (i : ℝ)) ^ n + 1) ≤ 1 := by
    intro i _
    have hNi : (2 : ℝ) ≤ N₀ + (i : ℝ) := by
      have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i; linarith
    have h1 : (1 : ℝ) ≤ (N₀ + (i : ℝ)) ^ n := by
      calc (1 : ℝ) = 1 ^ n := (one_pow n).symm
        _ ≤ (N₀ + (i : ℝ)) ^ n := pow_le_pow_left₀ (by norm_num) (by linarith) n
    have hden : (0 : ℝ) < (N₀ + (i : ℝ)) ^ n + 1 := by positivity
    rw [div_le_one hden]
    linarith
  have hweier :=
    prod_one_sub_ge_one_sub_sum (fun (i : ℕ) => 2 / ((N₀ + (i : ℝ)) ^ n + 1)) (range j) hy0 hy1
  have hxbound : ∀ i ∈ range j, 2 / ((N₀ + (i : ℝ)) ^ n + 1) ≤ 2 / (N₀ + (i : ℝ)) ^ 3 := by
    intro i _
    have hNi : (2 : ℝ) ≤ N₀ + (i : ℝ) := by
      have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i; linarith
    have hpow : (N₀ + (i : ℝ)) ^ 3 ≤ (N₀ + (i : ℝ)) ^ n :=
      pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ N₀ + (i : ℝ)) hn3
    have hden1 : (0 : ℝ) < (N₀ + (i : ℝ)) ^ n + 1 := by positivity
    have hden2 : (0 : ℝ) < (N₀ + (i : ℝ)) ^ 3 := by positivity
    rw [div_le_div_iff₀ hden1 hden2]
    nlinarith [hpow]
  have hsum_le : ∑ i ∈ range j, 2 / ((N₀ + (i : ℝ)) ^ n + 1) ≤
      ∑ i ∈ range j, 2 / (N₀ + (i : ℝ)) ^ 3 := Finset.sum_le_sum hxbound
  have hsumbound := sum_two_over_cube_bound N₀ hN₀ j
  have hB_le_half : 2 / N₀ ^ 3 + 1 / N₀ ^ 2 ≤ (1 : ℝ) / 2 := by
    have hN0pos : (0 : ℝ) < N₀ := by linarith
    rw [← sub_nonneg]
    have heq : (1 : ℝ) / 2 - (2 / N₀ ^ 3 + 1 / N₀ ^ 2) =
        (N₀ ^ 3 - 2 * N₀ - 4) / (2 * N₀ ^ 3) := by
      have hN0ne : (N₀ : ℝ) ≠ 0 := ne_of_gt hN0pos
      field_simp
      ring
    rw [heq]
    have hpoly : N₀ ^ 3 - 2 * N₀ - 4 = (N₀ - 2) * (N₀ ^ 2 + 2 * N₀ + 2) := by ring
    have hfactor_nonneg : (0 : ℝ) ≤ (N₀ - 2) * (N₀ ^ 2 + 2 * N₀ + 2) := by
      apply mul_nonneg (by linarith)
      nlinarith [sq_nonneg (N₀ + 1)]
    rw [hpoly]
    apply div_nonneg hfactor_nonneg
    positivity
  have hsum_le_half : ∑ i ∈ range j, 2 / ((N₀ + (i : ℝ)) ^ n + 1) ≤ 1 / 2 := by
    linarith [hsum_le, hsumbound, hB_le_half]
  rw [hprod_eq]
  linarith [hweier, hsum_le_half]
end RamanujanNested
end

set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Finset
open Filter Topology
namespace RamanujanNested
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) {N : ℝ} (hN : 2 ≤ N) :
    limitValNS n N = N := by
  by_contra hne'
  have hlt : limitValNS n N < N := lt_of_le_of_ne (limitValNS_le hn hN) hne'
  have hδ0_pos : 0 < deficitS n N := by unfold deficitS; linarith
  have hN0pos : (0 : ℝ) < N * (N - 1) := by nlinarith
  obtain ⟨j, hj⟩ := exists_nat_gt (2 * (N * (N - 1) / deficitS n N) - N)
  have hjnn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hNj : (2 : ℝ) ≤ N + (j : ℝ) := by linarith
  have hNjm1_pos : (0 : ℝ) < N + (j : ℝ) - 1 := by linarith
  have hlowraw := deficitS_quadratic_lower_odd hn hodd hN j
  have hprodhalf := prodShrink_ge_half hn hodd hN j
  have hbase_nonneg :
      (0 : ℝ) ≤ deficitS n N * ((N + (j : ℝ)) * (N + (j : ℝ) - 1)) / (N * (N - 1)) := by
    apply div_nonneg
    · apply mul_nonneg (deficitS_nonneg hn hN)
      nlinarith [hNj, hNjm1_pos]
    · linarith [hN0pos]
  have hlow : deficitS n N * ((N + (j : ℝ)) * (N + (j : ℝ) - 1)) / (N * (N - 1)) * (1 / 2) ≤
      deficitS n (N + (j : ℝ)) := by
    have hmul : deficitS n N * ((N + (j : ℝ)) * (N + (j : ℝ) - 1)) / (N * (N - 1)) * (1 / 2) ≤
        deficitS n N * ((N + (j : ℝ)) * (N + (j : ℝ) - 1)) / (N * (N - 1)) *
          (∏ i ∈ range j, shrinkFactor n (N + (i : ℝ))) :=
      mul_le_mul_of_nonneg_left hprodhalf hbase_nonneg
    linarith [hmul, hlowraw]
  have hceil := deficitS_le_ceiling hn hNj
  have hprod : 2 * (N * (N - 1)) < (N + (j : ℝ)) * deficitS n N := by
    have h1 : 2 * (N * (N - 1) / deficitS n N) < N + (j : ℝ) := by linarith
    have heq : 2 * (N * (N - 1) / deficitS n N) = (2 * (N * (N - 1))) / deficitS n N := by ring
    rw [heq] at h1
    rwa [div_lt_iff₀ hδ0_pos] at h1
  have hfinal : N + (j : ℝ) - 1 <
      deficitS n N * ((N + (j : ℝ)) * (N + (j : ℝ) - 1)) / (N * (N - 1)) * (1 / 2) := by
    have hgoal_equiv : N + (j : ℝ) - 1 <
        deficitS n N * ((N + (j : ℝ)) * (N + (j : ℝ) - 1)) / (N * (N - 1)) * (1 / 2) ↔
        2 * (N + (j : ℝ) - 1) < deficitS n N * ((N + (j : ℝ)) * (N + (j : ℝ) - 1)) / (N * (N - 1)) := by
      constructor <;> intro h <;> linarith
    rw [hgoal_equiv, lt_div_iff₀ hN0pos]
    nlinarith [mul_lt_mul_of_pos_right hprod hNjm1_pos]
  linarith [hlow, hceil, hfinal]
end RamanujanNested
