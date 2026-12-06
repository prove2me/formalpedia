-- Prove2me | solution 1 for ssc_d1_leaf_exponent
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:17:39.920772+00:00
-- url     : https://prove2.me/submissions/5299259f-0fb7-426c-a4c1-92b051645813

import Definitions.hex_79.hex_cb.Def_SscReachableLeaf
import Theorems.hex_29.hex_db.Thm_ssc_d1_cost_absorption
import Theorems.hex_e6.hex_76.Thm_ssc_d1_leaf_time

open Ssc Ssc.D1 Ssc.D1.ReachableLeaf

/-- The simultaneous edge and vertex enumeration fits the contraction time exponent. -/
theorem solution (C A s edges : ℕ) (hs : 2≤s)
    (leaf : edges≤leafThreshold s (Nat.clog 2 s)) :
    ((vertexWidth C A s+edges:ℕ):ℝ)≤(rate C A:ℝ)*cspExponent s := by
  let u := (s:ℝ)^(9/10:ℝ)
  have one : (1:ℝ)≤u := Real.one_le_rpow (by exact_mod_cast (by omega : 1≤s)) (by norm_num)
  have rounded : (degreeLimit s:ℝ)≤2*u := by
    have small : (degreeLimit s:ℝ)<u+1 := Nat.ceil_lt_add_one (by positivity : (0:ℝ)≤(s:ℝ)^(9/10:ℝ))
    linarith
  have bound : u≤4*cspExponent s := (ssc_d1_cost_absorption s hs).1
  have hE : (edges:ℝ)≤1+2*cspExponent s := (show (edges:ℝ)≤(leafThreshold s (Nat.clog 2 s):ℝ) by exact_mod_cast leaf).trans (ssc_d1_leaf_time s hs)
  have hV := mul_le_mul_of_nonneg_left (rounded.trans (show 2*u≤8*cspExponent s by linarith))
    (by positivity : (0:ℝ)≤((A+65*C+13:ℕ):ℝ))
  unfold vertexWidth rate
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hV ⊢
  nlinarith only [hV,hE,one,bound]
