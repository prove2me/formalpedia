-- Prove2me | solution 1 for ssc_cover_parameter_capacity
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:34:36.897356+00:00
-- url     : https://prove2.me/submissions/c2a4cc72-bf9e-4a40-9985-b2de47a5228a

import Definitions.hex_9e.hex_a0.Def_SscCoverParameters
import Theorems.hex_0d.hex_88.Thm_ssc_binomial_tail

open Ssc Ssc.CoverParameters

theorem solution (n m k : ℕ) :
    (Finset.range (k*ell n+1)).sum (fun j=>n.choose j)<(d n m k)^(ell n) := by
  let e := ell n
  let t := k*e
  have ep : 0<e := ellPos n
  change (Finset.range (t+1)).sum (fun j=>n.choose j)<(d n m k)^e
  by_cases good : feasible n k=true
  · have ranges := good
    simp only [feasible,Bool.and_eq_true,decide_eq_true_eq] at ranges
    have positive : 0<t := ranges.1
    have small : t≤n := ranges.2
    have bound := ssc_binomial_tail n t positive small
    let b := radix n k
    have hi : 6*n<t*b := Nat.lt_mul_div_succ _ positive
    have cast : 6*(n:ℝ)<(t:ℝ)*b := by exact_mod_cast hi
    have posR : 0<(t:ℝ) := by exact_mod_cast positive
    have rb : 6*(n:ℝ)/t ≤ (b:ℝ) := (div_le_iff₀ posR).2 (by linarith)
    have powered := pow_le_pow_left₀ (by positivity : 0≤6*(n:ℝ)/t) rb t
    rw [d,if_pos good,←pow_mul]
    change _<b^t
    exact_mod_cast bound.trans_le powered
  · rw [d,if_neg good]
    let u := (t+1)*2^n
    have mass : (Finset.range (t+1)).sum (fun j=>n.choose j)≤u :=
      (Finset.sum_le_sum (g:=fun _=>2^n) (fun j _=>Nat.choose_le_two_pow n j)).trans_eq (by simp [u])
    have lifted : u+m+2≤(u+m+2)^e := by
      simpa using Nat.pow_le_pow_right (n:=u+m+2) (by omega) ep
    exact mass.trans_lt ((by omega : u<u+m+2).trans_le lifted)
