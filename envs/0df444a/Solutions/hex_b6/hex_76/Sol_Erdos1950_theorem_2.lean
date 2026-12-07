-- Prove2me | solution 1 for Erdos1950.theorem_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-07T00:12:03.666834+00:00
-- url     : https://prove2.me/submissions/d94f792c-d897-47e9-981d-c82c8761cc74
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_41.hex_b5.Def_Erdos1950_Defs
import Theorems.hex_4b.hex_88.Thm_Erdos1950_odd_moment_bound

namespace Erdos1950

theorem repCount_le_two_of_even {n : ℕ} (he : Even n) : repCount n ≤ 2 := by
  let s : Set (ℕ × ℕ) := {kp | kp.2.Prime ∧ 2 ^ kp.1 + kp.2 = n}
  let f : ℕ × ℕ → Bool := fun kp ↦ decide (kp.1 = 0)
  have hp2 (k p : ℕ) (hk : k ≠ 0) (hp : p.Prime) (hs : 2^k + p = n) : p = 2 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    obtain ⟨u, hu⟩ := he
    have hpd : 2 ∣ p := by
      rw [pow_succ] at hs
      omega
    exact ((Nat.dvd_prime hp).1 hpd).resolve_left (by decide) |>.symm
  have hi : Set.InjOn f s := by
    rintro ⟨i,p⟩ hi ⟨j,q⟩ hj hij
    change p.Prime ∧ 2^i + p = n at hi
    change q.Prime ∧ 2^j + q = n at hj
    change decide (i = 0) = decide (j = 0) at hij
    by_cases h0 : i = 0
    · have h1 : j = 0 := by simpa [h0] using hij.symm
      subst i
      subst j
      simp only [pow_zero] at hi hj
      congr
      omega
    · have h1 : j ≠ 0 := by simpa [h0] using hij.symm
      have ep := hp2 i p h0 hi.1 hi.2
      have eq := hp2 j q h1 hj.1 hj.2
      subst p
      subst q
      have ex : 2^i = 2^j := by omega
      exact Prod.ext (Nat.pow_right_injective (by decide : 2 ≤ 2) ex) rfl
  change s.ncard ≤ 2
  have hc := Set.ncard_le_ncard_of_injOn f (t := (Set.univ : Set Bool))
    (fun _ _ ↦ Set.mem_univ _) hi Set.finite_univ
  simpa using hc

end Erdos1950


namespace Erdos1950

open scoped BigOperators

theorem even_moment_bound (k x : ℕ) :
    (∑ n ∈ (Finset.Icc 1 x).filter (fun n => n % 2 = 0),
      ((repCount n : ℝ) ^ k)) ≤ (2 : ℝ) ^ k * x := by
  let s := (Finset.Icc 1 x).filter (fun n => n % 2 = 0)
  change (∑ n ∈ s, ((repCount n : ℝ) ^ k)) ≤ _
  calc
    _ ≤ ∑ _ ∈ s, (2 : ℝ) ^ k := by
      exact Finset.sum_le_sum fun n hn =>
        pow_le_pow_left₀ (by positivity)
          (by exact_mod_cast repCount_le_two_of_even (Nat.even_iff.2 (Finset.mem_filter.mp hn).2)) _
    _ = (s.card : ℝ) * (2 : ℝ)^k := by simp
    _ ≤ (2 : ℝ)^k * x := by
      have hsc : s.card ≤ x := by
        simpa using Finset.card_filter_le (s := Finset.Icc 1 x) (fun n => n%2=0)
      rw [mul_comm ((2 : ℝ)^k) (x : ℝ)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsc) (by positivity)

end Erdos1950

namespace Erdos1950

open scoped BigOperators

theorem theorem_2_from_odd_moments (k : ℕ)
    (hodd : ∃ C : ℝ, ∀ x : ℕ,
      (∑ n ∈ (Finset.Icc 1 x).filter (fun n => n % 2 ≠ 0),
        (repCount n : ℝ)^k) ≤ C * x) :
    ∃ C : ℝ, ∀ x : ℕ, (∑ n ∈ Finset.Icc 1 x, ((repCount n : ℝ)^k)) ≤ C * x := by
  obtain ⟨C, hC⟩ := hodd
  refine ⟨(2 : ℝ)^k + C, fun x ↦ ?_⟩
  have he := even_moment_bound k x
  have ho := hC x
  rw [add_mul]
  rw [← Finset.sum_filter_add_sum_filter_not (p := fun n : ℕ => n % 2 = 0)]
  exact add_le_add he ho

end Erdos1950


open Erdos1950

theorem solution (k : ℕ) :
    ∃ C : ℝ, ∀ x : ℕ, (∑ n ∈ Finset.Icc 1 x, ((repCount n : ℝ)^k)) ≤ C * x :=
  theorem_2_from_odd_moments k (odd_moment_bound k)
