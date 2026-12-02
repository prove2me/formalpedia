-- Prove2me | solution 1 for HKOT23.ordered_sum_power
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T10:20:13.708417+00:00
-- url     : https://prove2.me/submissions/10db94d3-0e0d-4609-9370-08b32b0f9bca

import Mathlib
set_option autoImplicit false
namespace HKOT23
end HKOT23
open HKOT23

theorem solution {I R : Type*} [Fintype I] [Semiring R]
    (A : I → R) (k : ℕ) :
    (∑ i, A i)^k = ∑ word : Fin k → I, (List.ofFn (fun q => A (word q))).prod := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',ih,Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← (Fin.consEquiv (fun _ : Fin (k+1) => I)).sum_comp
      (fun word => (List.ofFn (fun q => A (word q))).prod)]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro word _
    simp [Fin.consEquiv,List.ofFn_succ]
