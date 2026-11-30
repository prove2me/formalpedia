-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.sumBd_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:32:13.25852+00:00
-- url     : https://prove2.me/submissions/43881d12-5f94-46e6-98d7-96e0e571e180

import Definitions.hex_9c.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SumBoundStatement
import Definitions.hex_f8.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SumBoundStatementPfA
import Theorems.hex_70.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_sumBd_weight
import Theorems.hex_2e.hex_f0.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_sumBd_exists_S
import Theorems.hex_44.hex_a3.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_sumBd_posDef_swap
import Theorems.hex_50.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_sumBd_isUpq_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up
open Matrix Topology Filter
open scoped Matrix ComplexOrder ENNReal
noncomputable section
variable {p q : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.AR.Up
theorem _root_.solution {Z : Matrix (Fin p) (Fin q) ℂ} (hZ : (1 - Z * Zᴴ).PosDef) :
    ∃ G : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ, IsUpq G ∧
      ∀ g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ, IsUpq g → ∀ s : ℝ,
        dpow (mob g Z) s = ((Complex.normSq (det (g * G).toBlocks₂₂))⁻¹) ^ s := by
  obtain ⟨S1, h1⟩ := sumBd_exists_S hZ
  obtain ⟨S2, h2⟩ := sumBd_exists_S (sumBd_posDef_swap hZ)
  have hS2 : IsUnit (det S2) := by
    have := congrArg det h2; rw [det_mul, det_mul, det_one] at this
    exact isUnit_iff_ne_zero.mpr (fun h0 => by rw [h0, mul_zero] at this; exact zero_ne_one this)
  have hS2i : S2 * S2⁻¹ = 1 := mul_nonsing_inv S2 hS2
  have hG : IsUpq (fromBlocks S1 (Z * S2) (Zᴴ * S1) S2) := by
    unfold IsUpq Jf
    rw [fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_one, Matrix.mul_zero,
      add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul]
    congr 1
    · rw [← h1]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]; abel
    · simp only [Matrix.mul_assoc]; abel
    · simp only [Matrix.mul_assoc]; abel
    · rw [← h2]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]; abel
  refine ⟨_, hG, fun g hg s => ?_⟩
  have hM := sumBd_isUpq_mul hg hG
  have hM12 : (g * fromBlocks S1 (Z * S2) (Zᴴ * S1) S2).toBlocks₁₂ =
      (g.toBlocks₁₁ * Z + g.toBlocks₁₂) * S2 := by
    conv_lhs => rw [← fromBlocks_toBlocks g]
    rw [fromBlocks_multiply, toBlocks_fromBlocks₁₂]; simp only [Matrix.add_mul, Matrix.mul_assoc]
  have hM22 : (g * fromBlocks S1 (Z * S2) (Zᴴ * S1) S2).toBlocks₂₂ =
      (g.toBlocks₂₁ * Z + g.toBlocks₂₂) * S2 := by
    conv_lhs => rw [← fromBlocks_toBlocks g]
    rw [fromBlocks_multiply, toBlocks_fromBlocks₂₂]; simp only [Matrix.add_mul, Matrix.mul_assoc]
  have hW : mob g Z = (g * fromBlocks S1 (Z * S2) (Zᴴ * S1) S2).toBlocks₁₂ *
      ((g * fromBlocks S1 (Z * S2) (Zᴴ * S1) S2).toBlocks₂₂)⁻¹ := by
    rw [hM12, hM22, Matrix.mul_inv_rev, mob]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc S2, hS2i, Matrix.one_mul]
  rw [dpow, hW, (sumBd_weight hM).2]
end ReciprocityTheory.ChartRestriction.G.AR.Up
