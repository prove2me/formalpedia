-- Prove2me | solution 1 for CompanionTheory.RgExh.Dec.L.AB.unit_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:18:53.50116+00:00
-- url     : https://prove2.me/submissions/1117991d-81e4-4199-a607-e74ab93c6ee1

import Definitions.hex_d2.hex_6e.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HilbertSchmidtNorms_ContinuousHs
import Definitions.hex_50.hex_6c.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HilbertSchmidtNorms_LineCurve
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped ENNReal
open CompanionTheory CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L CompanionTheory.RgExh.Dec.L.AB
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool} {S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ → ℂ)} {m : ℕ}
    {A : Fin m → Matrix (Fin n) (Fin n) ℂ} {ν : ∀ j, Measure (PSub ε (A j))} {τ : Fin m → S7.UJ ε → ℝ}
    {r : Fin m → ℝ} {Z : Fin m → Finset ℂ} {M c₁ R₀ C : ℝ}
namespace CompanionTheory.RgExh.Dec.L.AB
theorem _root_.solution (u : ℝ → ℂ) (ρ : ℝ) :
    ∫⁻ t in Set.Ioc (0 : ℝ) 1, ‖u t‖ₑ ^ 2 ≤
      ENNReal.ofReal (Real.exp (2 * |ρ|)) * ∫⁻ t in Set.Ioi (0 : ℝ), ‖u t‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (2 * ρ * t)) := by
  calc ∫⁻ t in Set.Ioc (0 : ℝ) 1, ‖u t‖ₑ ^ 2
      ≤ ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (Real.exp (2 * |ρ|)) * (‖u t‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (2 * ρ * t))) := by
        refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
        have h1 : (1 : ℝ) ≤ Real.exp (2 * |ρ|) * Real.exp (2 * ρ * t) := by
          rw [← Real.exp_add]
          apply Real.one_le_exp
          have : |ρ * t| ≤ |ρ| := by
            rw [abs_mul]
            have : |t| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
            calc |ρ| * |t| ≤ |ρ| * 1 := by gcongr
              _ = |ρ| := mul_one _
          have := neg_abs_le (ρ * t)
          nlinarith
        calc ‖u t‖ₑ ^ 2 = ‖u t‖ₑ ^ 2 * 1 := (mul_one _).symm
          _ ≤ ‖u t‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (2 * |ρ|) * Real.exp (2 * ρ * t)) := by
            gcongr
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal h1
          _ = _ := by
            rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
            ring
    _ = ENNReal.ofReal (Real.exp (2 * |ρ|)) * ∫⁻ t in Set.Ioc (0 : ℝ) 1, ‖u t‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (2 * ρ * t)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul' le_rfl (lintegral_mono_set Set.Ioc_subset_Ioi_self)
end CompanionTheory.RgExh.Dec.L.AB
