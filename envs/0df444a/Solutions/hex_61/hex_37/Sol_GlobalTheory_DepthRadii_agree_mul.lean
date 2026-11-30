-- Prove2me | solution 1 for GlobalTheory.DepthRadii.agree_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:48:07.342084+00:00
-- url     : https://prove2.me/submissions/f85090f1-fb22-488e-a7ec-8732d50673e7

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_86.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSolutionOrdGeRadius

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.DepthRadii
noncomputable section
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {M : ℕ} {ρ : Fin M → ℝ}
namespace GlobalTheory.DepthRadii
theorem _root_.solution {D : ℕ} {g g' h h' : MvPowerSeries (Fin M) C} (hg0 : constantCoeff g = 0)
    (hg0' : constantCoeff g' = 0) (hh0 : constantCoeff h = 0) (hh0' : constantCoeff h' = 0)
    (hg : Agree D g g') (hh : Agree D h h') : Agree (D + 1) (g * h) (g' * h') := by
  intro α hα
  rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  rintro ⟨β, γ⟩ hβγ
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hβγ
  dsimp only
  have hdeg : Finsupp.degree β + Finsupp.degree γ = Finsupp.degree α := by
    rw [← hβγ, map_add]
  by_cases hβ : β = 0
  · subst hβ
    simp only [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hg0, hg0', zero_mul]
  by_cases hγ : γ = 0
  · subst hγ
    simp only [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hh0, hh0', mul_zero]

  have hβd : Finsupp.degree β ≠ 0 := fun h0 => hβ ((Finsupp.degree_eq_zero_iff β).mp h0)
  have hγd : Finsupp.degree γ ≠ 0 := fun h0 => hγ ((Finsupp.degree_eq_zero_iff γ).mp h0)
  rw [hg β (by omega), hh γ (by omega)]
end GlobalTheory.DepthRadii
