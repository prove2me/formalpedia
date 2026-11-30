-- Prove2me | solution 1 for Auto.aux_faaDiBruno_ordered_product_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:46:50.607886+00:00
-- url     : https://prove2.me/submissions/1fe468a7-e094-464a-935f-efb8ba8f373f

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_6f.hex_5e.Thm_Auto_aux_C_gaussianBumpDecay_nonneg
public import Theorems.hex_d9.hex_47.Thm_Auto_aux_faaDiBruno_partSize_sum

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) (c : OrderedFinpartition N)
    (t b : ℝ) (hN : 0 < N) (ht : 0 ≤ t) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    ∏ j, (t ^ c.partSize j * C_gaussianBumpDecay (c.partSize j) (N + 2) * b ^ (N + 2)) ≤
      (∏ j, C_gaussianBumpDecay (c.partSize j) (N + 2)) *
        (t ^ N * b ^ (N + 2)) := by
  have hcpos : 0 < c.length := c.length_pos hN
  have hCnonneg (j : Fin c.length) :
      0 ≤ C_gaussianBumpDecay (c.partSize j) (N + 2) :=
    aux_C_gaussianBumpDecay_nonneg _ _
  have htpow : ∏ j, t ^ c.partSize j = t ^ N := by
    rw [Finset.prod_pow_eq_pow_sum, aux_faaDiBruno_partSize_sum]
  have hbprod : ∏ _j : Fin c.length, b ^ (N + 2) ≤ b ^ (N + 2) := by
    rw [Finset.prod_pow]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← pow_mul, Nat.mul_comm]
    have hle : N + 2 ≤ (N + 2) * c.length := Nat.le_mul_of_pos_right _ hcpos
    exact pow_le_pow_of_le_one hb0 hb1 hle
  calc
    ∏ j, (t ^ c.partSize j * C_gaussianBumpDecay (c.partSize j) (N + 2) * b ^ (N + 2)) =
        (∏ j, t ^ c.partSize j) *
          (∏ j, C_gaussianBumpDecay (c.partSize j) (N + 2)) *
            ∏ _j : Fin c.length, b ^ (N + 2) := by
      simp_rw [mul_assoc]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    _ ≤ t ^ N * (∏ j, C_gaussianBumpDecay (c.partSize j) (N + 2)) * b ^ (N + 2) := by
      rw [htpow]
      apply mul_le_mul_of_nonneg_left hbprod
      exact mul_nonneg (pow_nonneg ht _)
        (Finset.prod_nonneg fun j _ => hCnonneg j)
    _ = (∏ j, C_gaussianBumpDecay (c.partSize j) (N + 2)) *
        (t ^ N * b ^ (N + 2)) := by
      ring
end Auto
