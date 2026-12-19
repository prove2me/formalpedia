-- Prove2me | solution 1 for RobustTechReg.lemma_10
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T13:22:40.822538+00:00
-- url     : https://prove2.me/submissions/911698ae-363c-4705-9be1-b282aca2a2f3
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_93.hex_a6.Thm_RobustTechReg_lemma_10_finite
import Theorems.hex_84.hex_75.Thm_RobustTechReg_lemma_10_interval

set_option autoImplicit false

open MeasureTheory

open RobustTechReg in
theorem solution (L : TechSpace) (μ₀ : ℝ) (hμ₀ : μ₀ ∈ Set.Icc (0 : ℝ) 1) (v : StatePayoff)
    (hv : IsPrincipalPayoff v) (g : ℝ → ℝ) (hg : StrictMono g) (hgc : ConvexOn ℝ Set.univ g)
    (hmono : Monotone (woPath (v.comp g) L μ₀))
    (hrc : ∀ l, ContinuousWithinAt (woPath (v.comp g) L μ₀) (Set.Ici l) l) :
    ∃ f : Measure (ℝ × ℝ), IsDirectExtremal L (v.comp g) f ∧ SolvesNStar L μ₀ v (v.comp g) f := by
  rcases L.discrete_or_continuous with hfin | ⟨a, b, hab, hL⟩
  · exact lemma_10_finite L hfin μ₀ hμ₀ v hv g hg
  · exact lemma_10_interval L a b hab hL μ₀ hμ₀ v hv g hg hgc hmono hrc
