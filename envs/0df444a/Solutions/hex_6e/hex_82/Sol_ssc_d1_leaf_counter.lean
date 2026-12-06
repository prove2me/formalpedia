-- Prove2me | solution 1 for ssc_d1_leaf_counter
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:21.819183+00:00
-- url     : https://prove2.me/submissions/b22334fc-0348-43ee-ba03-f0c4a3545cef

import Theorems.hex_e6.hex_76.Thm_ssc_d1_leaf_time
import Theorems.hex_f4.hex_d4.Thm_ssc_csp_absorbs_polynomial
import Theorems.hex_af.hex_79.Thm_ssc_tm_counter_enumeration


theorem solution (s M : ℕ) (hs : 2≤s) (leaf : M≤Ssc.D1.leafThreshold s (Nat.clog 2 s)) :
    (∀ xs : List Bool, xs.length=M → ∃ t≤1+(3*M+4)*Ssc.bitsValue xs,
      Ssc.after Ssc.assignmentCounter (Ssc.counterInput M) t=some (Ssc.counterVisit xs)) ∧
    ∃ t, Ssc.HaltsUsing Ssc.assignmentCounter (Ssc.counterInput M) (fun out => out=[]) t (M+2) ∧
      (t:ℝ)≤(2:ℝ)^(1+66*Ssc.cspExponent s) := by
  obtain ⟨visits,t,cap,run⟩ := ssc_tm_counter_enumeration M
  refine ⟨visits,t,run,?_⟩
  have Lpos := Nat.clog_pos (by decide : 1<2) (show 1<s by omega)
  have kpos := Nat.sqrt_pos.mpr Lpos
  have sCap : M≤s := leaf.trans ((ceilDiv_le_iff_le_mul kpos).mpr (Nat.le_mul_of_pos_left _ kpos))
  have small := (show (M:ℝ)≤Ssc.D1.leafThreshold s (Nat.clog 2 s) by exact_mod_cast leaf).trans (ssc_d1_leaf_time s hs)
  have coeff : 3*M+5≤(s+2)^2 := by nlinarith
  have lim : t≤(3*M+5)*2^M := cap.trans (by nlinarith [Nat.one_le_two_pow (n:=M)])
  have poly := ssc_csp_absorbs_polynomial s 2 hs
  have times : (t:ℝ) ≤ (((s+2:ℕ):ℝ)^2)*(2:ℝ)^M := by exact_mod_cast lim.trans (Nat.mul_le_mul_right _ coeff)
  calc
    _ ≤ _ := times
    _ ≤ (2:ℝ)^(64*Ssc.cspExponent s)*2^(1+2*Ssc.cspExponent s) := by
      apply mul_le_mul
      · norm_num at poly ⊢
        exact poly
      · rw [←Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) small
      · positivity
      · positivity
    _ = _ := by rw [←Real.rpow_add (by norm_num)]; congr 1; ring
