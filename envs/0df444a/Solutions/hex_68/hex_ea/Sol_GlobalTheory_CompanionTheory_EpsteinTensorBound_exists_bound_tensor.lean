-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EpsteinTensorBound.exists_bound_tensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:08:03.624154+00:00
-- url     : https://prove2.me/submissions/976a318e-c80c-4ef0-98b8-49189c29071b

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_ce.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EpsteinSeriesAbsoluteConvergence
import Theorems.hex_99.hex_aa.Thm_GlobalTheory_CompanionTheory_EpsteinTensorBound_exists_norm_schwartz_lrow_le
import Theorems.hex_61.hex_be.Thm_GlobalTheory_CompanionTheory_EpsteinTensorBound_mem_ideal_of_row
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_ab.hex_2f.Thm_GroundTheory_Automorphic_FourierWhittaker_IsUSmooth_continuous
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_59.hex_b7.Thm_GroundTheory_Global_exists_subset_idealFiniteAdeles
import Theorems.hex_5a.hex_4c.Thm_GroundTheory_Global_finiteZetaBound_nonneg
import Theorems.hex_9a.hex_0d.Thm_GroundTheory_Global_ideleModule_rpow_eq
import Theorems.hex_da.hex_82.Thm_GroundTheory_Global_infiniteZetaBound_nonneg
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
set_option synthInstance.maxSize 1000
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical nonZeroDivisors
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EpsteinTensorBound
open Ad3.R GroundTheory.Automorphic.Adele2 IdeleGroup
namespace GlobalTheory.CompanionTheory.EpsteinTensorBound
theorem _root_.solution (φ : 𝓢(Fin 2 → mixedEmbedding.mixedSpace ℚ, ℂ)) {g : (Fin 2 → Af) → ℂ}
    (hg : g ∈ finiteSchwartzBruhat2 ℚ) (τ : ℝ) :
    ∃ C : ℝ, ∃ k : ℕ, ∃ L : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ, 0 ≤ C ∧ 2 * τ + 2 < k ∧
      ∀ (z : Jd) (κ : G2), κ ∈ (maxCompact : Subgroup G2) →
        ‖schwartzBruhatTensor2 φ g (lrow z κ)‖ * md z ^ τ ≤
          C * (infiniteZetaBound τ k (toInfinite ℚ z) * finiteZetaBound L τ (toFinite ℚ z)) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 2 * τ + 2 < k := exists_nat_gt _
  obtain ⟨C₁, hC₁, hφ⟩ := exists_norm_schwartz_lrow_le φ k
  obtain ⟨M, hM⟩ := hg.1.continuous.bounded_above_of_compact_support hg.2
  have hcpt : IsCompact (tsupport g) := hg.2
  obtain ⟨L, hL⟩ := exists_subset_idealFiniteAdeles
    ((hcpt.image (continuous_apply (0 : Fin 2))).union (hcpt.image (continuous_apply (1 : Fin 2))))
  refine ⟨C₁ * max M 0, k, L, by positivity, hk, fun z κ hκ ↦ ?_⟩
  set a := toInfinite ℚ z
  set b := toFinite ℚ z
  have hinf : ‖φ (Adele2.infPart (lrow z κ))‖ *
      ∏ w, ‖(a : InfiniteAdeleRing ℚ) w‖ ^ ((w.mult : ℝ) * τ) ≤ C₁ * infiniteZetaBound τ k a := by
    calc ‖φ (Adele2.infPart (lrow z κ))‖ * ∏ w, ‖(a : InfiniteAdeleRing ℚ) w‖ ^ ((w.mult : ℝ) * τ)
        ≤ (C₁ * ∏ w, ((1 + ‖(a : InfiniteAdeleRing ℚ) w‖) ^ k)⁻¹) *
            ∏ w, ‖(a : InfiniteAdeleRing ℚ) w‖ ^ ((w.mult : ℝ) * τ) :=
          mul_le_mul_of_nonneg_right (hφ z κ hκ) (Finset.prod_nonneg fun w _ ↦ by positivity)
      _ = C₁ * infiniteZetaBound τ k a := by
          rw [mul_assoc, ← Finset.prod_mul_distrib, infiniteZetaBound]
          congr 1
          refine Finset.prod_congr rfl fun w _ ↦ ?_
          rw [div_eq_mul_inv, mul_comm]
  have hI := infiniteZetaBound_nonneg τ k a
  unfold schwartzBruhatTensor2
  by_cases hb : (b : Af) ∈ idealFiniteAdeles L
  · have hfz : finiteZetaBound L τ b = finiteModule (ofFinite b) ^ τ := by
      rw [finiteZetaBound, if_pos hb]
    rw [hfz, md, ideleModule_rpow_eq, norm_mul]
    have hgM : ‖g (Adele2.finPart (lrow z κ))‖ ≤ max M 0 := (hM _).trans (le_max_left _ _)
    have hfm : 0 ≤ finiteModule (ofFinite b) ^ τ := by
      have := finiteModule_pos (ofFinite b)
      positivity
    calc ‖φ (Adele2.infPart (lrow z κ))‖ * ‖g (Adele2.finPart (lrow z κ))‖ *
          ((∏ w, ‖(a : InfiniteAdeleRing ℚ) w‖ ^ ((w.mult : ℝ) * τ)) *
            finiteModule (ofFinite b) ^ τ)
        = (‖φ (Adele2.infPart (lrow z κ))‖ *
            ∏ w, ‖(a : InfiniteAdeleRing ℚ) w‖ ^ ((w.mult : ℝ) * τ)) *
              ‖g (Adele2.finPart (lrow z κ))‖ * finiteModule (ofFinite b) ^ τ := by ring
      _ ≤ (C₁ * infiniteZetaBound τ k a) * max M 0 * finiteModule (ofFinite b) ^ τ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hinf hgM (norm_nonneg _) (mul_nonneg hC₁ hI)) hfm
      _ = C₁ * max M 0 * (infiniteZetaBound τ k a * finiteModule (ofFinite b) ^ τ) := by ring
  · have hg0 : g (Adele2.finPart (lrow z κ)) = 0 := by
      by_contra h
      have hs := subset_tsupport g h
      refine hb (mem_ideal_of_row z hκ fun j ↦ ?_)
      fin_cases j
      · exact hL (Or.inl ⟨_, hs, rfl⟩)
      · exact hL (Or.inr ⟨_, hs, rfl⟩)
    rw [hg0, mul_zero, norm_zero, zero_mul]
    exact mul_nonneg (by positivity) (mul_nonneg hI (finiteZetaBound_nonneg _ _ _))
end GlobalTheory.CompanionTheory.EpsteinTensorBound
