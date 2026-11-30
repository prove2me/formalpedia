-- Prove2me | solution 1 for CompanionTheory.ThKR.LL.quad_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-24T23:05:43.467729+00:00
-- url     : https://prove2.me/submissions/5013e88b-320e-4419-9876-3508135ca657

import Definitions.hex_3b.hex_1d.Def_CompanionTheory_ThickeningEstimates_LieGroupReduction_NormExpSubLe
import Definitions.hex_77.hex_1f.Def_CompanionTheory_ThickeningEstimates_LieGroupReduction_LocalLift
import Theorems.hex_57.hex_31.Thm_CompanionTheory_ThKR_LL_bl_apply
import Theorems.hex_df.hex_3c.Thm_CompanionTheory_ThKR_LL_fou_mq_fouInv
import Theorems.hex_fe.hex_7f.Thm_CompanionTheory_ThKR_LL_mq_apply
import Theorems.hex_00.hex_2e.Thm_CompanionTheory_ThKR_LL_vf_apply
import Theorems.hex_7b.hex_89.Thm_GlobalTheory_RealWeil_quad_fromBlocks


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex SchwartzMap Matrix GlobalTheory.RealWeil CompanionTheory.ThKF.E Filter Topology LineDeriv
open scoped Real RealInnerProductSpace FourierTransform
open CompanionTheory CompanionTheory.ThKR CompanionTheory.ThKR.LL
variable {l : Type} [Fintype l] [DecidableEq l]
namespace CompanionTheory.ThKR.LL
theorem _root_.solution {X : Matrix (l ⊕ l) (l ⊕ l) ℝ} (hX : X ∈ LieAlgebra.Symplectic.sp l ℝ) (f : Sch l) :
    quad X f = mq (bl Sum.inr Sum.inl X) f + vf (-bl Sum.inl Sum.inl X) f +
      fou l (mq (-bl Sum.inl Sum.inr X) (fouInv l f)) - ((X.toBlocks₁₁.trace / 2 : ℝ) : ℂ) • f := by
  ext x
  have h := quad_fromBlocks (A := X.toBlocks₁₁) (B := X.toBlocks₁₂) (C := X.toBlocks₂₁) (D := X.toBlocks₂₂)
    (by rwa [fromBlocks_toBlocks]) f x
  rw [fromBlocks_toBlocks] at h
  have h2 := fou_mq_fouInv X.toBlocks₁₂ f
  have h3 : vf (-bl Sum.inl Sum.inl X) f x =
      -∑ j, ∑ k, (X.toBlocks₁₁ j k : ℂ) * x k * (∂_{(EuclideanSpace.single j 1 : Eu l)} f) x := by
    have : bl Sum.inl Sum.inl X x = ∑ j, ∑ k, (X.toBlocks₁₁ j k * x k) • (EuclideanSpace.single j 1 : Eu l) := by
      ext a
      simp [bl_apply, Pi.single_apply, toBlocks₁₁, Finset.sum_apply]
    rw [vf_apply, ContinuousLinearMap.neg_apply, this]
    simp [lineDerivOp_apply_eq_fderiv]
  have h4 : mq (bl Sum.inr Sum.inl X) f x = -(π * I * ∑ j, ∑ k, (X.toBlocks₂₁ j k : ℂ) * x j * x k * f x) := by
    have : ⟪x, bl Sum.inr Sum.inl X x⟫ = x ⬝ᵥ X.toBlocks₂₁ *ᵥ x := inner_toEuclideanCLM _ _ _
    rw [mq_apply, this]
    simp only [dotProduct, mulVec]
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  simp only [SchwartzMap.sub_apply, SchwartzMap.add_apply]
  rw [h, h3, h4]
  erw [h2]
  simp only [SchwartzMap.smul_apply, SchwartzMap.sum_apply, smul_eq_mul]
  push_cast
  ring
end CompanionTheory.ThKR.LL
