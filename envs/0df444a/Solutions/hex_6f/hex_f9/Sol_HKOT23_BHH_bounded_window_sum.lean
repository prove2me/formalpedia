-- Prove2me | solution 1 for HKOT23.BHH.bounded_window_sum
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T09:51:49.714153+00:00
-- url     : https://prove2.me/submissions/7124b8ce-acc8-40fa-86f1-9f661c2f170f

import Mathlib
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {I : Type*} [Fintype I] [DecidableEq I]
    (window : I → Finset I) (f : I → ℝ) (hf : ∀ i,0 ≤ f i)
    (L : ℝ) (hcount : ∀ j,((Finset.univ.filter (fun i => j ∈ window i)).card:ℝ) ≤ L) :
    (∑ i,∑ j ∈ window i,f j) ≤ L*(∑ j,f j) := by
  classical
  have hsum : (∑ i,∑ j ∈ window i,f j)=
      ∑ j,((Finset.univ.filter (fun i => j ∈ window i)).card:ℝ)*f j := by
    calc
      _ = ∑ i,∑ j : I,if j ∈ window i then f j else 0 := by
        congr 1
        funext i
        simp
      _ = ∑ j,∑ i : I,if j ∈ window i then f j else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← Finset.sum_filter]
        simp
  rw [hsum,Finset.mul_sum]
  exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hcount j) (hf j))
