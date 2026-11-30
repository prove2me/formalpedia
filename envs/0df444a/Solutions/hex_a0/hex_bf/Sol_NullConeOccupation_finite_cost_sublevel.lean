-- Prove2me | solution 1 for NullConeOccupation.finite_cost_sublevel
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T01:11:11.313245+00:00
-- url     : https://prove2.me/submissions/d82bdc9d-cb74-4cea-ab7f-27076403fdee

import Mathlib

theorem solution {ι : Type*} (freq : ι → ℝ) (E c : ℝ) (hc : 0 < c)
    (floor : ∀ i, c ≤ freq i) (modes : Finite {i : ι // freq i ≤ E}) :
    Finite {n : ι →₀ ℕ // n.sum (fun i k => (k : ℝ) * freq i) ≤ E} := by
  classical
  let A := {n : ι →₀ ℕ // n.sum (fun i k => (k : ℝ) * freq i) ≤ E}
  let I := {i : ι // freq i ≤ E}
  letI : Finite I := modes
  obtain ⟨B, hB⟩ := exists_nat_gt (E / c)
  have hfreq (i : ι) : 0 ≤ freq i := hc.le.trans (floor i)
  have hcost (x : A) (i : ι) (hi : x.1 i ≠ 0) :
      (x.1 i : ℝ) * freq i ≤ E := by
    have hsum : (x.1 i : ℝ) * freq i ≤
        ∑ j ∈ x.1.support, (x.1 j : ℝ) * freq j :=
      Finset.single_le_sum (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hfreq j))
        (Finsupp.mem_support_iff.mpr hi)
    exact hsum.trans x.2
  have hmode (x : A) (i : ι) (hi : x.1 i ≠ 0) : freq i ≤ E := by
    have hnat : 1 ≤ x.1 i := by omega
    have hreal : (1 : ℝ) ≤ (x.1 i : ℝ) := by exact_mod_cast hnat
    simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right hreal (hfreq i)).trans (hcost x i hi)
  have hoccupancy (x : A) (i : ι) : x.1 i < B + 1 := by
    by_cases hi : x.1 i = 0
    · simp [hi]
    · have hnum : (x.1 i : ℝ) ≤ E / c :=
        (le_div_iff₀ hc).2
          ((mul_le_mul_of_nonneg_left (floor i) (Nat.cast_nonneg _)).trans (hcost x i hi))
      have hnat : x.1 i < B := by exact_mod_cast hnum.trans_lt hB
      exact Nat.lt_succ_of_lt hnat
  let code : A → I → Fin (B + 1) := fun x i => ⟨x.1 i.1, hoccupancy x i.1⟩
  refine Finite.of_injective code ?_
  intro x y heq
  apply Subtype.ext
  ext i
  by_cases hi : freq i ≤ E
  · exact congrArg Fin.val (congrFun heq (⟨i, hi⟩ : I))
  · have hx : x.1 i = 0 := by by_contra hn; exact hi (hmode x i hn)
    have hy : y.1 i = 0 := by by_contra hn; exact hi (hmode y i hn)
    exact hx.trans hy.symm
