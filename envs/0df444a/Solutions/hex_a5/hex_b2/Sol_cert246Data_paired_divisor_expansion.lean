-- Prove2me | solution 1 for cert246Data.paired_divisor_expansion
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T21:00:04.082572+00:00
-- url     : https://prove2.me/submissions/df61b649-c548-4ee3-b25f-2da0dd3b5573

import Definitions.hex_65.hex_9e.Def_PG246_SieveSums
open PrimeGaps Finset
open scoped PrimeGaps.sieveModulus

theorem solution {k : ℕ} (h : Fin k → ℕ) (l : (Fin k → ℕ) → ℝ)
    (D : Finset (Fin k → ℕ)) (hl : ∀ d, d ∉ D → l d = 0)
    (N : ℕ) (v : ZMod (W N)) :
    let X := (Ioc N (2*N)).filter (fun n : ℕ => (n : ZMod (W N)) = v)
    let Y := fun d e : Fin k → ℕ => X.filter (fun n => ∀ i, Nat.lcm (d i) (e i) ∣ n + h i)
    S₁ h l N v = ∑ d ∈ D, ∑ e ∈ D, l d * l e * ((Y d e).card : ℝ) ∧
    S₂ h l N v = ∑ d ∈ D, ∑ e ∈ D, l d * l e *
      ∑ n ∈ Y d e, ((univ.filter fun i => (n + h i).Prime).card : ℝ) := by
  classical
  intro X Y
  have aux (f : ℕ → ℝ) :
      ∑ n ∈ X, f n * weight h l n =
      ∑ d ∈ D, ∑ e ∈ D, l d * l e * ∑ n ∈ Y d e, f n := by
    let P := fun (n : ℕ) (d : Fin k → ℕ) => ∀ i, d i ∣ n + h i
    have eq (n : ℕ) (hn : n ∈ X) :
        weight h l n = (∑ d ∈ D, if P n d then l d else 0)^2 := by
      have hn' := (mem_Ioc.mp (mem_filter.mp hn).1).1
      unfold weight
      rw [← sum_filter]
      congr 1
      symm
      apply sum_subset
      · intro d hd
        exact Fintype.mem_piFinset.mpr fun i => Nat.mem_divisors.mpr
          ⟨(mem_filter.mp hd).2 i, by omega⟩
      · intro d hd hne
        exact hl d fun hD => hne (mem_filter.mpr ⟨hD, fun i =>
          (Nat.mem_divisors.mp (Fintype.mem_piFinset.mp hd i)).1⟩)
    calc
      _ = ∑ n ∈ X, ∑ d ∈ D, ∑ e ∈ D,
          (if ∀ i, Nat.lcm (d i) (e i) ∣ n + h i then l d * l e * f n else 0) := by
        refine sum_congr rfl fun n hn => ?_
        rw [eq n hn, pow_two, sum_mul]
        simp only [mul_sum]
        refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
        have iff : (∀ i, Nat.lcm (d i) (e i) ∣ n + h i) ↔ P n d ∧ P n e := by
          simp only [P, Nat.lcm_dvd_iff, forall_and]
        by_cases hd : P n d <;> by_cases he : P n e <;> simp [iff, hd, he, mul_comm]
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun d _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun e _ => ?_
        simp [Y, sum_filter, mul_sum, mul_ite]
  constructor
  · simpa [S₁, X] using aux (fun _ => 1)
  · exact aux (fun n => ((univ.filter fun i => (n + h i).Prime).card : ℝ))
