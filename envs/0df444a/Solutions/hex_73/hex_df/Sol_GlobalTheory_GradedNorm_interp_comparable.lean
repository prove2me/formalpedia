-- Prove2me | solution 1 for GlobalTheory.GradedNorm.interp_comparable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:32:42.283577+00:00
-- url     : https://prove2.me/submissions/3fbb5f60-e870-4fd9-af19-486c77cd0d0f

import Mathlib
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_96.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComparableHermitianFormsDetBounds
import Definitions.hex_b7.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvexCombinationMetricSandwich
import Definitions.hex_d4.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedFormComparisonPosSemidef
import Theorems.hex_73.hex_8a.Thm_GlobalTheory_GradedNorm_mix_comparable_of_le
import Theorems.hex_8d.hex_28.Thm_GlobalTheory_GradedNorm_transpose_smul_sub
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f7.hex_1f.Thm_GlobalTheory_CompMetric_comparable_metrics
import Theorems.hex_bd.hex_10.Thm_GlobalTheory_Frames_Model_FrChg_isUnit
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_2c.hex_06.Thm_GlobalTheory_LieMet_dualGram_posDef
import Theorems.hex_0d.hex_d8.Thm_GlobalTheory_PerfectPairing_Val_isUnit
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_89.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_eB
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder Matrix
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GradedNorm
open Matrix GlobalTheory.LieMet
namespace GlobalTheory.GradedNorm
theorem _root_.solution : ∀ (n : ℕ) (B B₀ : Matrix (Fin n) (Fin n) ℂ) (s r R κ C : ℝ), B.PosDef → B₀.PosDef → 1 ≤ r →
    r ≤ Real.sqrt R → 2 ≤ R → 0 ≤ C → 2 * C + 2 < κ → s ∈ Set.Icc (0 : ℝ) 1 → 1 - s ≤ (r / R) ^ κ →
    (((r ^ C : ℝ) : ℂ) • B₀ - B).PosSemidef → (((r ^ C : ℝ) : ℂ) • B - B₀).PosSemidef →
    ((((1 - R⁻¹)⁻¹ : ℝ) : ℂ) • B - GlobalTheory.GradedNorm.mix s B₀ B).PosSemidef ∧
      ((((1 - R⁻¹)⁻¹ : ℝ) : ℂ) • GlobalTheory.GradedNorm.mix s B₀ B - B).PosSemidef ∧
      ((((1 - R⁻¹)⁻¹ : ℝ) : ℂ) • B - GlobalTheory.GradedNorm.mixDual s B₀ B).PosSemidef ∧
      ((((1 - R⁻¹)⁻¹ : ℝ) : ℂ) • GlobalTheory.GradedNorm.mixDual s B₀ B - B).PosSemidef := by
  intro n B B₀ s r R κ C hB hB₀ hr hrR hR hC hκ hs hs' hge hle
  obtain ⟨a1, a2⟩ := mix_comparable_of_le hB hB₀ hr hrR hR hC hκ hs hs' hle
  refine ⟨a1, a2, ?_⟩
  have hrC : 1 ≤ r ^ C := Real.one_le_rpow hr hC
  obtain ⟨-, d2, -⟩ := GlobalTheory.CompMetric.comparable_metrics n B B₀ (r ^ C) hrC hB hB₀ hge hle
  have hd : (((r ^ C : ℝ) : ℂ) • dualGram B - dualGram B₀).PosSemidef := by
    have := d2.transpose
    rwa [transpose_smul_sub] at this
  have hB' := dualGram_posDef hB
  have hB₀' := dualGram_posDef hB₀
  obtain ⟨b1, b2⟩ := mix_comparable_of_le hB' hB₀' hr hrR hR hC hκ hs hs' hd
  have hR0 : 0 < R := by linarith
  have hq : 0 < 1 - R⁻¹ := by
    have : R⁻¹ ≤ 1 / 2 := by rw [inv_eq_one_div]; exact div_le_div_of_nonneg_left zero_le_one two_pos hR
    linarith
  have hq1 : 1 - R⁻¹ ≤ 1 := by have : 0 < R⁻¹ := inv_pos.2 hR0; linarith
  have hm : 1 ≤ (1 - R⁻¹)⁻¹ := one_le_inv₀ hq |>.2 hq1
  obtain ⟨c1, c2, -⟩ := GlobalTheory.CompMetric.comparable_metrics n (mix s (dualGram B₀) (dualGram B)) (dualGram B) _ hm
    (mix_posDef hs hB₀' hB') hB' b1 b2
  have eB : (dualGram B)⁻¹ᵀ = B := dualGram_dualGram ((isUnit_iff_isUnit_det _).1 hB.isUnit)
  have eM : (mix s (dualGram B₀) (dualGram B))⁻¹ᵀ = mixDual s B₀ B := rfl
  refine ⟨?_, ?_⟩
  · have := c1.transpose
    rwa [transpose_smul_sub, eB, eM] at this
  · have := c2.transpose
    rwa [transpose_smul_sub, eB, eM] at this
end GlobalTheory.GradedNorm
