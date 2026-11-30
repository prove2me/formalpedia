-- Prove2me | solution 1 for CountingLinExt33.eq_7_sum
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T09:23:14.679683+00:00
-- url     : https://prove2.me/submissions/61e341a4-2995-459f-b150-f26a141178d0

import Mathlib
import Definitions.hex_1a.hex_5f.Def_FCP_LinearExtensions
import Definitions.hex_a3.hex_b8.Def_CountingLinExt33_Main_Orders
import Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics

open CountingLinExt33.Main

namespace CountingLinExt33

private theorem eq7_stateSum_le (b s : ℕ) :
    stateSum b s ≤ 2 ^ s * ∑ m ∈ Finset.Nat.antidiagonalTuple (s + 1) b, ∏ i, (m i + 1) := by
  unfold stateSum
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m _
  have hprod : (∏ i : Fin s, (m i.succ + 2)) ≤
      ∏ i : Fin s, (2 * (m i.succ + 1)) := by
    apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    intro i _
    omega
  rw [Finset.prod_mul_distrib, Fin.prod_const] at hprod
  rw [Fin.prod_univ_succ (fun i : Fin (s + 1) => m i + 1)]
  simpa only [mul_left_comm] using Nat.mul_le_mul_left (m 0 + 1) hprod

private theorem eq7_coeff_pow (p : PowerSeries ℤ) (k b : ℕ) :
    PowerSeries.coeff b (p ^ k) =
      ∑ m ∈ Finset.Nat.antidiagonalTuple k b, ∏ i, PowerSeries.coeff (m i) p := by
  classical
  rw [← Fin.prod_const k p, PowerSeries.coeff_prod]
  let e : (Fin k →₀ ℕ) ≃ (Fin k → ℕ) := Finsupp.equivFunOnFinite
  refine Finset.sum_bij' (fun f _ => e f) (fun m _ => e.symm m) ?_ ?_ ?_ ?_ ?_
  · intro f hf
    exact Finset.Nat.mem_antidiagonalTuple.mpr (Finset.mem_finsuppAntidiag.mp hf).1
  · intro m hm
    exact Finset.mem_finsuppAntidiag.mpr
      ⟨Finset.Nat.mem_antidiagonalTuple.mp hm, Finset.subset_univ _⟩
  · intro f _
    exact e.symm_apply_apply f
  · intro m _
    exact e.apply_symm_apply m
  · intro f _
    rfl

private theorem eq7_product_sum (b s : ℕ) :
    ∑ m ∈ Finset.Nat.antidiagonalTuple (s + 1) b, ∏ i, (m i + 1) =
      Nat.choose (b + 2 * s + 1) (2 * s + 1) := by
  let geo : PowerSeries ℤ := PowerSeries.mk 1
  have hcoeff (n : ℕ) : PowerSeries.coeff n (geo ^ 2) = (n : ℤ) + 1 := by
    change PowerSeries.coeff n ((PowerSeries.mk 1 : PowerSeries ℤ) ^ (1 + 1)) = _
    rw [PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.coeff_mk, Nat.choose_one_right]
    push_cast
    ring
  have hexponent : 2 * (s + 1) = (2 * s + 1) + 1 := by omega
  have hsum :
      (∑ m ∈ Finset.Nat.antidiagonalTuple (s + 1) b, ∏ i, ((m i : ℤ) + 1)) =
        (Nat.choose (b + 2 * s + 1) (2 * s + 1) : ℤ) := by
    calc
      _ = PowerSeries.coeff b ((geo ^ 2) ^ (s + 1)) := by
        rw [eq7_coeff_pow]
        simp only [hcoeff]
      _ = _ := by
        rw [← pow_mul, hexponent]
        change PowerSeries.coeff b ((PowerSeries.mk 1 : PowerSeries ℤ) ^ ((2 * s + 1) + 1)) = _
        rw [PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.coeff_mk]
        have htop : 2 * s + 1 + b = b + 2 * s + 1 := by omega
        rw [htop]
  exact_mod_cast hsum

end CountingLinExt33

theorem solution (b s : ℕ) :
    CountingLinExt33.stateSum b s ≤
      2 ^ s * ∑ m ∈ Finset.Nat.antidiagonalTuple (s + 1) b, ∏ i, (m i + 1) ∧
    ∑ m ∈ Finset.Nat.antidiagonalTuple (s + 1) b, ∏ i, (m i + 1)
      = Nat.choose (b + 2 * s + 1) (2 * s + 1) :=
  ⟨CountingLinExt33.eq7_stateSum_le b s, CountingLinExt33.eq7_product_sum b s⟩

#print axioms solution
