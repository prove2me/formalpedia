-- Prove2me | solution 1 for QuarterSumLadder.quartic_apply_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T01:59:11.306234+00:00
-- url     : https://prove2.me/submissions/a5608cf1-d12b-4bbb-ad3e-3ee2360b06f7

module
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Definitions.hex_0d.hex_15.Def_QuarterSumLadder_Basic
public import Theorems.hex_a0.hex_95.Thm_QuarterSumLadder_gi_re
public import Theorems.hex_fc.hex_ff.Thm_QuarterSumLadder_gi_im
public import Theorems.hex_76.hex_c1.Thm_QuarterSumLadder_pm_gi_pow_two_mul
public import Theorems.hex_e4.hex_24.Thm_QuarterSumLadder_exists_generator
public import Theorems.hex_b3.hex_9a.Thm_QuarterSumLadder_quartic_apply_generator
public import Theorems.hex_18.hex_a4.Thm_QuarterSumLadder_neg_one_eq_generator_pow
attribute [local simp] QuarterSumLadder.gi_re
attribute [local simp] QuarterSumLadder.gi_im

set_option autoImplicit true
@[expose] public section
public section
open QuarterSumLadder
variable {p : ℕ} [hp : Fact p.Prime]
variable (χ : MulChar (ZMod p) GaussianInt) (hχ : orderOf χ = 4)
include hχ
namespace QuarterSumLadder
theorem _root_.solution (hp8 : p % 8 = 5) : χ (-1) = -1 := by
  obtain ⟨g, hgo, hg⟩ := exists_generator (p := p)
  have hp2 : p ≠ 2 := by omega
  rw [← neg_one_eq_generator_pow hp2 hgo, Units.val_pow_eq_pow_val, map_pow,
    show (p - 1) / 2 = 2 * (2 * (p / 8) + 1) by omega,
    pm_gi_pow_two_mul (quartic_apply_generator χ hχ hg)]
  simp [pow_succ, pow_mul]
end QuarterSumLadder
