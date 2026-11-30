-- Prove2me | solution 1 for Auto.aux_compareBracketsNat_base
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:47:27.092316+00:00
-- url     : https://prove2.me/submissions/17eef65b-5fb3-4637-a5f0-a850fcf058aa

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) {lam mu x y : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hlammu : lam ≤ mu)
    (hxy : lam * |y| ≤ mu * |x|) :
    mu⁻¹ ^ N * bracketBump x ^ N ≤ lam⁻¹ ^ N * bracketBump y ^ N := by
  have hden : lam * (1 + |y|) ≤ mu * (1 + |x|) := by
    calc
      lam * (1 + |y|) = lam + lam * |y| := by ring
      _ ≤ mu + mu * |x| := add_le_add hlammu hxy
      _ = mu * (1 + |x|) := by ring
  have hleft : 0 < lam * (1 + |y|) := mul_pos hlam (by positivity)
  have hbase : (mu * (1 + |x|))⁻¹ ≤ (lam * (1 + |y|))⁻¹ := by
    simpa [one_div] using one_div_le_one_div_of_le hleft hden
  have hp : (mu * (1 + |x|))⁻¹ ^ N ≤ (lam * (1 + |y|))⁻¹ ^ N :=
    pow_le_pow_left₀ (by positivity) hbase N
  calc
    mu⁻¹ ^ N * bracketBump x ^ N = (mu * (1 + |x|))⁻¹ ^ N := by
      rw [bracketBump, ← mul_pow]
      congr 1
      field_simp
    _ ≤ (lam * (1 + |y|))⁻¹ ^ N := hp
    _ = lam⁻¹ ^ N * bracketBump y ^ N := by
      rw [bracketBump, ← mul_pow]
      congr 1
      field_simp
end Auto
