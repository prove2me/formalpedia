-- Prove2me | solution 1 for N4Code.linPsi_nonneg_of_succ_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:41:35.357142+00:00
-- url     : https://prove2.me/submissions/f077b5de-d684-4f6e-92d9-091e658910fa

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_e3.hex_f1.Thm_N4Code_linPsi_eq_sum_diff

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (d : ℕ) (hd : 1 ≤ d)
    (h : ∀ i : ℕ, i < d → linAlpha3 C t (i + 1) ≥ linAlpha5 C t i) :
    0 ≤ linPsi C t d := by
  rw [linPsi_eq_sum_diff C t d hd]
  exact Finset.sum_nonneg (fun i hi => sub_nonneg.mpr (by
    have hsub : d - 1 + 1 = d := Nat.sub_add_cancel hd
    have hle' : i + 1 ≤ d - 1 + 1 := Nat.succ_le_succ (Finset.mem_Icc.mp hi).2
    have hid : i < d := by
      have hle : i + 1 ≤ d := by rwa [hsub] at hle'
      exact Nat.lt_of_succ_le hle
    exact_mod_cast h i hid))
end N4Code
