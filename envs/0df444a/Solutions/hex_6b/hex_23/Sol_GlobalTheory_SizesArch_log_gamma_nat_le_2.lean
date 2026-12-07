-- Prove2me | solution 2 for GlobalTheory.SizesArch.log_gamma_nat_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T02:13:33.783983+00:00
-- url     : https://prove2.me/submissions/80400d3f-95a2-4b83-9999-1e1ccdfd3956

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_6f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightOfSizeBound
import Definitions.hex_cf.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FundamentalDomainNormalisingConstants
import Definitions.hex_f2.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogCmConstantAddLogDerivativeLeSquareTopBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SqTop GlobalTheory.FunObj.SqNum GlobalTheory.CMVal
noncomputable section
open GlobalTheory GlobalTheory.SizesArch
open Formalism.BasicNotions NumberField
theorem solution (n : ℕ) (hn : 1 ≤ n) : Real.log (Real.Gamma n) ≤ n * Real.log n := by 
  have hn0 : n ≠ 0 := by omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  push_cast
  rw [Real.Gamma_nat_eq_factorial]
  have hfac : (m.factorial : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ (m + 1) := by
    exact_mod_cast (Nat.factorial_le_pow m).trans
      ((Nat.pow_le_pow_left (Nat.le_succ m) m).trans (Nat.pow_le_pow_right (Nat.succ_pos m) (Nat.le_succ m)))
  calc Real.log (m.factorial : ℝ)
      ≤ Real.log (((m + 1 : ℕ) : ℝ) ^ (m + 1)) := Real.log_le_log (by positivity) hfac
    _ = ((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) := Real.log_pow _ _
    _ = ((m : ℝ) + 1) * Real.log ((m : ℝ) + 1) := by push_cast; rfl
