-- Prove2me | solution 1 for GlobalTheory.T.deep_cone_weight_ratio_bound
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:22:17.384738+00:00
-- url     : https://prove2.me/submissions/48f1652d-da5a-4672-87ec-f7f6cade7b63

import Mathlib
import Definitions.hex_a4.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DeepConeWeightRatioBound
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_3e.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabUpTo
import Definitions.hex_df.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DeepConeWeightRatioBoundStatement
import Theorems.hex_b3.hex_92.Thm_GlobalTheory_CompanionTheory_CFin_Ratio_cnt_le_card
import Theorems.hex_49.hex_3c.Thm_GlobalTheory_CompanionTheory_CFin_Ratio_one_le_bnd
import Theorems.hex_c0.hex_2f.Thm_GlobalTheory_CompanionTheory_CFin_Ratio_t_pair
import Theorems.hex_27.hex_8c.Thm_GlobalTheory_CompanionTheory_CFin_Ratio_wt_zero
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.CompanionTheory.CFin
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal
noncomputable section
namespace GlobalTheory.CompanionTheory.CFin.Ratio
theorem ratio_bounded : ∀ (r m : ℕ) (c t₁ : ℝ), 0 < c → 1 ≤ t₁ → ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ cone r c,
    ∀ u v : Idx r m, lev m (deep t₁ t) u = lev m (deep t₁ t) v → wt m t u ≤ R * wt m t v := by
  intro r m c t₁ hc ht1
  have hB := one_le_bnd (r := r) hc ht1
  have hB0 : 0 < bnd r c t₁ := lt_of_lt_of_le one_pos hB
  have hBB : bnd r c t₁ ≤ bnd r c t₁ ^ 2 := by nlinarith
  refine ⟨bnd r c t₁ ^ 2, by positivity, ?_⟩
  intro t ht u v huv
  have zero_case : ∀ u v : Idx r m, lev m (deep t₁ t) u = 0 → lev m (deep t₁ t) v = 0 →
      wt m t u ≤ bnd r c t₁ ^ 2 * wt m t v := by
    intro u v hu hv
    have a := (wt_zero hc ht1 ht m u hu).2
    have b := (wt_zero hc ht1 ht m v hv).1
    calc wt m t u ≤ bnd r c t₁ := a
      _ = bnd r c t₁ ^ 2 * (bnd r c t₁)⁻¹ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left b (by positivity)
  have hcl := cnt_le_card (deep t₁ t)
  rcases u with i | k | i <;> rcases v with l | k' | l
  · simp only [lev] at huv
    have h := (t_pair hc ht1 ht (i := i) (l := l) (by linarith)).1
    show t i ≤ bnd r c t₁ ^ 2 * t l
    exact h.trans (mul_le_mul_of_nonneg_right hBB (ht.1 l).le)
  · exact zero_case _ _ (by simp only [lev] at huv ⊢; linarith) (by simp only [lev])
  · exact zero_case _ _ (by simp only [lev] at huv ⊢; linarith [hcl i, hcl l])
      (by simp only [lev] at huv ⊢; linarith [hcl i, hcl l])
  · exact zero_case _ _ (by simp only [lev]) (by simp only [lev] at huv ⊢; linarith)
  · exact zero_case _ _ (by simp only [lev]) (by simp only [lev])
  · exact zero_case _ _ (by simp only [lev]) (by simp only [lev] at huv ⊢; linarith)
  · exact zero_case _ _ (by simp only [lev] at huv ⊢; linarith [hcl i, hcl l])
      (by simp only [lev] at huv ⊢; linarith [hcl i, hcl l])
  · exact zero_case _ _ (by simp only [lev] at huv ⊢; linarith) (by simp only [lev])
  · simp only [lev] at huv
    have h := (t_pair hc ht1 ht (i := i) (l := l) (by linarith)).2
    have hti := ht.1 i
    have htl := ht.1 l
    show (t i)⁻¹ ≤ bnd r c t₁ ^ 2 * (t l)⁻¹
    calc (t i)⁻¹ = (t i)⁻¹ * t l * (t l)⁻¹ := by field_simp
      _ ≤ (t i)⁻¹ * (bnd r c t₁ * t i) * (t l)⁻¹ := by gcongr
      _ = bnd r c t₁ * (t l)⁻¹ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hBB (inv_pos.mpr htl).le
end GlobalTheory.CompanionTheory.CFin.Ratio
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.CompanionTheory.CFin
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal
set_option maxHeartbeats 1000000
theorem solution : ∀ (r m : ℕ) (c t₁ : ℝ), 0 < c → 1 ≤ t₁ → ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ cone r c, ∀ u v : Idx r m, lev m (deep t₁ t) u = lev m (deep t₁ t) v → wt m t u ≤ R * wt m t v := by
  first | exact @GlobalTheory.CompanionTheory.CFin.Ratio.ratio_bounded | exact GlobalTheory.CompanionTheory.CFin.Ratio.ratio_bounded | (intros; apply GlobalTheory.CompanionTheory.CFin.Ratio.ratio_bounded <;> assumption)
