-- Prove2me | solution 1 for sum_sq_sum_le_sq_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T01:35:55.415785+00:00
-- url     : https://prove2.me/submissions/3d5ae3b4-05aa-48df-b03b-6645bf361ccf

module
public import Definitions.hex_1a.hex_eb.Def_LeanPool_BlockSpectralSensitivity_Spectral_OpNorm
public import Definitions.hex_77.hex_9a.Def_LeanPool_BlockSpectralSensitivity_Composition
public import Definitions.hex_f1.hex_08.Def_LeanPool_BlockSpectralSensitivity_Spectral_Multiplicative
public import Theorems.hex_06.hex_6c.Thm_BSLambda_card_nbrs
public import Theorems.hex_1f.hex_c5.Thm_BSLambda_flipSet_apply_eq_self_iff
public import Theorems.hex_45.hex_02.Thm_BSLambda_flipSet_apply_of_mem
public import Theorems.hex_29.hex_5b.Thm_BSLambda_flipSet_apply_of_notMem
public import Theorems.hex_b3.hex_d7.Thm_BSLambda_flipSet_empty
public import Theorems.hex_c4.hex_b9.Thm_BSLambda_flipSet_flipSet
public import Theorems.hex_f3.hex_ba.Thm_BSLambda_flipSet_left_inj
public import Theorems.hex_74.hex_ba.Thm_BSLambda_flipSet_zeroInput_apply
public import Theorems.hex_e6.hex_f1.Thm_BSLambda_hammingDist_flipSet
public import Theorems.hex_e3.hex_6b.Thm_BSLambda_iterBlock_zero
public import Theorems.hex_f8.hex_14.Thm_BSLambda_iterFun_zero
public import Theorems.hex_67.hex_7a.Thm_BSLambda_sum_adj_row
public import Theorems.hex_f1.hex_20.Thm_BSLambda_zeroInput_apply
attribute [local simp] BSLambda.card_nbrs
attribute [local simp] BSLambda.flipSet_apply_eq_self_iff
attribute [local simp] BSLambda.flipSet_apply_of_mem
attribute [local simp] BSLambda.flipSet_apply_of_notMem
attribute [local simp] BSLambda.flipSet_empty
attribute [local simp] BSLambda.flipSet_flipSet
attribute [local simp] BSLambda.flipSet_left_inj
attribute [local simp] BSLambda.flipSet_zeroInput_apply
attribute [local simp] BSLambda.hammingDist_flipSet
attribute [local simp] BSLambda.iterBlock_zero
attribute [local simp] BSLambda.iterFun_zero
attribute [local simp] BSLambda.sum_adj_row
attribute [local simp] BSLambda.zeroInput_apply



set_option autoImplicit true
@[expose] public section
public section
theorem _root_.solution {X Y : Type*} [Fintype X] [Fintype Y] (F : Y → X → ℝ) (t : Y → ℝ)
    (ht0 : ∀ y, 0 ≤ t y) (ht : ∀ y, ∑ x, F y x ^ 2 ≤ t y ^ 2) :
    ∑ x, (∑ y, F y x) ^ 2 ≤ (∑ y, t y) ^ 2 := by
  have hn (y : Y) : ‖(WithLp.toLp 2 (F y) : EuclideanSpace ℝ X)‖ ≤ t y := by
    refine (sq_le_sq₀ (norm_nonneg _) (ht0 y)).mp ?_
    rw [EuclideanSpace.norm_sq_eq]
    simpa [Real.norm_eq_abs, sq_abs] using ht y
  have key : ‖∑ y, (WithLp.toLp 2 (F y) : EuclideanSpace ℝ X)‖ ≤ ∑ y, t y :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ ↦ hn y)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) key 2
  rw [EuclideanSpace.norm_sq_eq] at hsq
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ ↦ ?_)) hsq
  simp [Real.norm_eq_abs, sq_abs, Finset.sum_apply]
