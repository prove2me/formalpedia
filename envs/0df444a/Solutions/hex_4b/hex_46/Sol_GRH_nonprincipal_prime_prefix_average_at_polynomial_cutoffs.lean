-- Prove2me | solution 1 for GRH.nonprincipal_prime_prefix_average_at_polynomial_cutoffs
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T05:27:51.118655+00:00
-- url     : https://prove2.me/submissions/0cf00b38-14e2-4275-a494-3cae0df034e0

import Theorems.hex_c9.hex_ff.Thm_GRH_finite_signed_prime_prefix_average_equals_ramp_difference
import Theorems.hex_a4.hex_98.Thm_GRH_nonprincipal_prime_only_corrected_ramp_at_verified_boundary
import Mathlib
open Finset ArithmeticFunction

theorem solution (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hn : χ ≠ 1) :
    let r : ℝ := 0.8749570698
    let f := fun i : ℕ => (if i.Prime then Real.log i else 0)*(χ (i:ZMod q)).re
    let V := fun k L : ℕ => (k:ℝ)*∑ n ∈ Ico k L,
      (∑ i ∈ range (n+1), f i)/((n:ℝ)*((n:ℝ)+1))
    let W := fun k M : ℕ => ∑ p ∈ range (M+1) with p.Prime,
      Real.log p*(χ (p:ZMod q)).re*((k:ℝ)/(max k p:ℕ)-(k:ℝ)/M)
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ k L : ℕ, 2 ≤ k → k ≤ L → |V k L| ≤ (2*B)*(k:ℝ)^r) ∧
      (∀ k M L : ℕ, 2 ≤ k → k ≤ M → M ≤ L →
        |V k L-W k M| ≤ (2*B)*(k:ℝ)*(M:ℝ)^(r-1)) ∧
      (∀ k m L : ℕ, 2 ≤ k → 1 ≤ m → k^m ≤ L →
        |V k L-W k (k^m)| ≤ (2*B)*(k:ℝ)^(1+(m:ℝ)*(r-1))) := by
  let r : ℝ := 0.8749570698
  let f := fun i : ℕ => (if i.Prime then Real.log i else 0)*(χ (i:ZMod q)).re
  let d := (deriv χ.LFunction 1 / χ.LFunction 1).re +
    ∑' i : ℕ, (if i.Prime then 0 else vonMangoldt i)*(χ (i:ZMod q)).re/i
  let P := fun n : ℕ => (∑ i ∈ range (n+1), f i*max ((n:ℝ)/i-1) 0)+(n:ℝ)*d
  let V := fun k L : ℕ => (k:ℝ)*∑ n ∈ Ico k L,
    (∑ i ∈ range (n+1), f i)/((n:ℝ)*((n:ℝ)+1))
  let W := fun k M : ℕ => ∑ p ∈ range (M+1) with p.Prime,
    Real.log p*(χ (p:ZMod q)).re*((k:ℝ)/(max k p:ℕ)-(k:ℝ)/M)
  have hf : f 0 = 0 := by simp [f]
  obtain ⟨B,hB,h⟩ := GRH.nonprincipal_prime_only_corrected_ramp_at_verified_boundary q χ hn
  change ∀ n : ℕ, 2 ≤ n → |P n| ≤ B*(n:ℝ)^r at h
  have eqs (k M : ℕ) (hk : 2 ≤ k) (hm : k ≤ M) :
      V k M = W k M ∧ P k + V k M = ((k:ℝ)/M)*P M := by
    have e := GRH.finite_signed_prime_prefix_average_equals_ramp_difference f hf d k M (by omega) hm
    refine ⟨e.1.trans ?_,e.2⟩
    dsimp only [W]
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hp : i.Prime <;> simp [f,hp]
  have tail (k M : ℕ) (hk : 2 ≤ k) (hm : k ≤ M) :
      |((k:ℝ)/M)*P M| ≤ B*(k:ℝ)*(M:ℝ)^(r-1) := by
    have hM : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
    have a : 0 ≤ (k:ℝ)/M := by positivity
    rw [abs_mul,abs_of_nonneg a]
    calc
      _ ≤ ((k:ℝ)/M)*(B*(M:ℝ)^r) := mul_le_mul_of_nonneg_left (h M (hk.trans hm)) a
      _ = _ := by rw [Real.rpow_sub_one hM.ne']; ring
  have mono (k M L : ℕ) (hk : 2 ≤ k) (hm : k ≤ M) (hl : M ≤ L) :
      B*(k:ℝ)*(L:ℝ)^(r-1) ≤ B*(k:ℝ)*(M:ℝ)^(r-1) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (show 0 < M by omega))
      (by exact_mod_cast hl) (by norm_num [r])
  have point (k L : ℕ) (hk : 2 ≤ k) (hl : k ≤ L) : |V k L| ≤ (2*B)*(k:ℝ)^r := by
    have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
    have e := (eqs k L hk hl).2
    have t := (tail k L hk hl).trans (mono k k L hk le_rfl hl)
    have s : B*(k:ℝ)*(k:ℝ)^(r-1) = B*(k:ℝ)^r := by
      rw [Real.rpow_sub_one hk'.ne']; field_simp
    rw [s] at t
    calc
      |V k L| = |((k:ℝ)/L)*P L-P k| := by rw [←e]; congr 1; ring
      _ ≤ |((k:ℝ)/L)*P L|+|P k| := abs_sub _ _
      _ ≤ B*(k:ℝ)^r+B*(k:ℝ)^r := add_le_add t (h k hk)
      _ = _ := by ring
  have compare (k M L : ℕ) (hk : 2 ≤ k) (hm : k ≤ M) (hl : M ≤ L) :
      |V k L-W k M| ≤ (2*B)*(k:ℝ)*(M:ℝ)^(r-1) := by
    have em := eqs k M hk hm
    have el := (eqs k L hk (hm.trans hl)).2
    have tl := (tail k L hk (hm.trans hl)).trans (mono k M L hk hm hl)
    have tm := tail k M hk hm
    calc
      |V k L-W k M| = |((k:ℝ)/L)*P L-((k:ℝ)/M)*P M| := by
        rw [←em.1,←em.2,←el]; congr 1; ring
      _ ≤ |((k:ℝ)/L)*P L|+|((k:ℝ)/M)*P M| := abs_sub _ _
      _ ≤ B*(k:ℝ)*(M:ℝ)^(r-1)+B*(k:ℝ)*(M:ℝ)^(r-1) := add_le_add tl tm
      _ = _ := by ring
  refine ⟨B,hB,point,compare,?_⟩
  intro k m L hk hm hl
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hkm : k ≤ k^m := by simpa using (Nat.pow_le_pow_right (by omega : 0 < k) hm)
  have t := compare k (k^m) L hk hkm hl
  change |V k L-W k (k^m)| ≤ (2*B)*(k:ℝ)^(1+(m:ℝ)*(r-1))
  rw [Real.rpow_add hk',Real.rpow_one,Real.rpow_mul hk'.le,Real.rpow_natCast,←mul_assoc]
  simpa only [Nat.cast_pow] using t
