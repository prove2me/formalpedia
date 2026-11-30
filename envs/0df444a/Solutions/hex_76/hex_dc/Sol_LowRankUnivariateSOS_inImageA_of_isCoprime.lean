-- Prove2me | solution 1 for LowRankUnivariateSOS.inImageA_of_isCoprime
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T03:57:51.477687+00:00
-- url     : https://prove2.me/submissions/19ae6588-b11c-45c1-a078-3adfcb864ec9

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
import Theorems.hex_47.hex_55.Thm_LowRankUnivariateSOS_A_smul_right
import Theorems.hex_93.hex_c8.Thm_LowRankUnivariateSOS_sigma2_smul
import Theorems.hex_48.hex_50.Thm_LowRankUnivariateSOS_sigma2_perpPair
import Theorems.hex_59.hex_fa.Thm_LowRankUnivariateSOS_sigma2_scalePair
attribute [local simp] LowRankUnivariateSOS.scalePair_fst
attribute [local simp] LowRankUnivariateSOS.scalePair_snd
attribute [local simp] LowRankUnivariateSOS.perpPair_fst
attribute [local simp] LowRankUnivariateSOS.perpPair_snd
attribute [local simp] LowRankUnivariateSOS.smul_fst
attribute [local simp] LowRankUnivariateSOS.smul_snd
attribute [local simp] LowRankUnivariateSOS.A_scalePair_left
attribute [local simp] LowRankUnivariateSOS.A_smul_right
attribute [local simp] LowRankUnivariateSOS.sigma2_smul
attribute [local simp] LowRankUnivariateSOS.sigma2_perpPair
attribute [local simp] LowRankUnivariateSOS.sigma2_scalePair

set_option autoImplicit true
noncomputable section
open LowRankUnivariateSOS
namespace LowRankUnivariateSOS
theorem _root_.solution (u : UPair) (hu : IsCoprime u.fst u.snd) (q : Poly) :
    InImageA u q := by
  rcases hu with ⟨a, b, hab⟩
  refine ⟨⟨a * q, b * q⟩, ?_⟩
  calc
    A u ⟨a * q, b * q⟩ = (a * u.fst + b * u.snd) * q := by
      simp [A]
      ring
    _ = q := by rw [hab, one_mul]
end LowRankUnivariateSOS
