-- Prove2me | solution 1 for NullConeAreaSpread.complete_born_score
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T09:20:40.281691+00:00
-- url     : https://prove2.me/submissions/2c782d8a-b51b-4a5f-86fc-760c21b71219

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
open scoped BigOperators


namespace NullConeTwoSource
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
noncomputable def openScore (x v : H) : ℝ := ‖inner ℂ x v‖^2 / ‖v‖^2
end NullConeTwoSource
namespace NullConeAreaSpread

open NullConeTwoSource
open scoped BigOperators
noncomputable section

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

theorem checked_complete_born_score [CompleteSpace H] [CompleteSpace K]
    {ι : Type*} [Fintype ι] (F : H →L[ℂ] K)
    (b : OrthonormalBasis ι ℂ K) (ψ : H) {Z : ℝ} (hZ : 0 < Z) :
    (∑ i, (‖F.adjoint (b i)‖^2 / Z) * openScore ψ (F.adjoint (b i))) =
      ‖F ψ‖^2 / Z := by
  calc
    _ = ∑ i, ‖inner ℂ (F ψ) (b i)‖^2 / Z := by
      apply Finset.sum_congr rfl
      intro i _
      rw [openScore, ← F.adjoint_inner_right]
      by_cases hz : F.adjoint (b i) = 0
      · simp [hz]
      · have hd : ‖F.adjoint (b i)‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hz)
        field_simp [hZ.ne', hd]
    _ = ‖F ψ‖^2 / Z := by
      rw [← Finset.sum_div, b.sum_sq_norm_inner_left]

end
end NullConeAreaSpread

theorem solution {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]  [CompleteSpace H] [CompleteSpace K]
    {ι : Type*} [Fintype ι] (F : H →L[ℂ] K)
    (b : OrthonormalBasis ι ℂ K) (ψ : H) {Z : ℝ} (hZ : 0 < Z) :
    (∑ i, (‖F.adjoint (b i)‖^2 / Z) * (‖inner ℂ ψ (F.adjoint (b i))‖^2 / ‖F.adjoint (b i)‖^2)) =
      ‖F ψ‖^2 / Z := by
  exact NullConeAreaSpread.checked_complete_born_score F b ψ hZ
