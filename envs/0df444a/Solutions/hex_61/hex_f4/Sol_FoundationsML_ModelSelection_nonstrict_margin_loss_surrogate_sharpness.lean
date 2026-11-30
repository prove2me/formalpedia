-- Prove2me | solution 1 for FoundationsML.ModelSelection.nonstrict_margin_loss_surrogate_sharpness
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:39:58.886722+00:00
-- url     : https://prove2.me/submissions/384df2fe-ba02-460b-8c08-e1b121af1db7

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss

open MeasureTheory

open FoundationsML.ModelSelection in
theorem solution :
    (∀ (x : Unit) (u : ℝ),
      PhiLossPointwise (fun _ : Unit => (1 / 2 : ℝ)) (fun t => max 0 (1 + t)) x 0 ≤
        PhiLossPointwise (fun _ : Unit => (1 / 2 : ℝ)) (fun t => max 0 (1 + t)) x u) ∧
    (∀ s c : ℝ, 1 ≤ s → 0 < c → ∀ x : Unit,
      |BayesScore (fun _ : Unit => (1 / 2 : ℝ)) x| ^ s ≤
        c ^ s * (PhiLossPointwise (fun _ : Unit => (1 / 2 : ℝ)) (fun t => max 0 (1 + t)) x 0 -
          PhiLossPointwise (fun _ : Unit => (1 / 2 : ℝ)) (fun t => max 0 (1 + t)) x 0)) ∧
    ∀ s c : ℝ, 1 ≤ s → 0 < c →
      2 * c * (ExpectedPhiLoss (Measure.dirac ()) (fun _ : Unit => (1 / 2 : ℝ))
          (fun t => max 0 (1 + t)) (fun _ => 0) -
        ExpectedPhiLoss (Measure.dirac ()) (fun _ : Unit => (1 / 2 : ℝ))
          (fun t => max 0 (1 + t)) (fun _ => 0)) ^ (1 / s) <
      (∫ x, ((fun _ : Unit => (1 / 2 : ℝ)) x * (if (fun _ : Unit => (0 : ℝ)) x ≤ 0 then (1 : ℝ) else 0) +
          (1 - (fun _ : Unit => (1 / 2 : ℝ)) x) *
            (if 0 ≤ (fun _ : Unit => (0 : ℝ)) x then (1 : ℝ) else 0)) ∂(Measure.dirac ())) -
        ∫ x, min ((fun _ : Unit => (1 / 2 : ℝ)) x) (1 - (fun _ : Unit => (1 / 2 : ℝ)) x)
          ∂(Measure.dirac ()) := by
  refine ⟨fun x u => ?_, fun s c hs hc x => ?_, fun s c hs hc => ?_⟩
  · simp only [PhiLossPointwise]
    have h1 : 1 - u ≤ max 0 (1 + -u) := by rw [← sub_eq_add_neg]; exact le_max_right _ _
    have h2 : 1 + u ≤ max 0 (1 + u) := le_max_right _ _
    norm_num
    linarith
  · simp only [BayesScore, sub_self, abs_zero, mul_zero]
    rw [Real.zero_rpow (by linarith)]
  · simp only [sub_self]
    rw [Real.zero_rpow (by positivity), integral_dirac, integral_dirac]
    norm_num
