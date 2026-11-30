-- Prove2me | solution 1 for LowRankUnivariateSOS.A_smul_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T03:54:58.01385+00:00
-- url     : https://prove2.me/submissions/3839177c-5d2d-4cf6-bc7a-bb6e2b39ca00

import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Definitions.hex_72.hex_6c.Def_LowRankUnivariateSOS_Certificate
import Definitions.hex_cc.hex_eb.Def_LowRankUnivariateSOS_H1Case
import Theorems.hex_7d.hex_f5.Thm_LowRankUnivariateSOS_scalePair_fst
import Theorems.hex_1a.hex_8e.Thm_LowRankUnivariateSOS_scalePair_snd
import Theorems.hex_af.hex_51.Thm_LowRankUnivariateSOS_perpPair_fst
import Theorems.hex_4c.hex_a5.Thm_LowRankUnivariateSOS_perpPair_snd
import Theorems.hex_40.hex_f1.Thm_LowRankUnivariateSOS_smul_fst
import Theorems.hex_77.hex_86.Thm_LowRankUnivariateSOS_smul_snd
import Theorems.hex_d5.hex_39.Thm_LowRankUnivariateSOS_A_scalePair_left
attribute [local simp] LowRankUnivariateSOS.scalePair_fst
attribute [local simp] LowRankUnivariateSOS.scalePair_snd
attribute [local simp] LowRankUnivariateSOS.perpPair_fst
attribute [local simp] LowRankUnivariateSOS.perpPair_snd
attribute [local simp] LowRankUnivariateSOS.smul_fst
attribute [local simp] LowRankUnivariateSOS.smul_snd
attribute [local simp] LowRankUnivariateSOS.A_scalePair_left

set_option autoImplicit true
noncomputable section
open LowRankUnivariateSOS
namespace LowRankUnivariateSOS
theorem _root_.solution (a : ℝ) (u v : UPair) :
    A u (a • v) = a • A u v := by
  simp [A, Polynomial.smul_eq_C_mul]
  ring_nf
end LowRankUnivariateSOS
