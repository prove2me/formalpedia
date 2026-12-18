-- Prove2me | solution 1 for InfoPotentialQIC.lemma_6_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:06:02.210847+00:00
-- url     : https://prove2.me/submissions/de3cacd9-bdb8-4f6d-bd6d-57d3d04a80f3

import Mathlib
import Definitions.hex_3f.hex_8e.Def_InfoPotentialQIC_Reduced
import Theorems.hex_5c.hex_96.Thm_InfoPotentialQIC_lemma_A_2
import Theorems.hex_3a.hex_52.Thm_InfoPotentialQIC_lemma_A_4
import Theorems.hex_28.hex_d2.Thm_InfoPotentialQIC_lemma_A_5

open Matrix ComplexConjugate
open scoped ComplexOrder Kronecker

open InfoPotentialQIC in
/-- Yao and Zhou, arXiv:2609.39328v2, Lemma 6.5, p. 22. -/
theorem solution (u z s : ℝ) (ω : ℂ) (hu : u ∈ Set.Icc (1 : ℝ) 2) (hz : z ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hω : ‖ω‖ ≤ 1) :
    1 / 2 * (1 - ω.re) * z - 128 / 3 * (1 - s) - 442 * z ^ 2 ≤
      Fu u (rhoHat s ω z) (sigmaTQ s ω z) - Fu u (rhoHat 1 1 z) (sigmaTQ 1 1 z) := by
  have h1 : ‖(1 : ℂ)‖ ≤ 1 := by simp
  -- Lemma A.2: replace the overlap `s` by `1`
  have hA2 := abs_le.mp (lemma_A_2 u z s ω hu hz hs hω)
  -- Lemma A.4 at `ω` and at `1`: replace the second block by a pure one
  have hA4 := abs_le.mp (lemma_A_4 u z ω hu hz hω)
  have hA4' := abs_le.mp (lemma_A_4 u z 1 hu hz h1)
  -- Lemma A.5 at `ω` and at `1`: first-order expansion, and `κ_u ≥ 1/2`
  have hA5 := abs_le.mp ((lemma_A_5).1 u hu z hz ω hω)
  have hA5' := abs_le.mp ((lemma_A_5).1 u hu z hz 1 h1)
  have hκ := (lemma_A_5).2.2 u hu
  have hre1 : (1 : ℂ).re = 1 := Complex.one_re
  rw [hre1] at hA5'
  have hωre : ω.re ≤ 1 := (Complex.re_le_norm ω).trans hω
  have hz0 : 0 ≤ z := hz.1
  have hkey : 1 / 2 * (1 - ω.re) * z ≤ kappaU u * z * (1 - ω.re) := by
    have h0 : 0 ≤ z * (1 - ω.re) := mul_nonneg hz0 (by linarith)
    nlinarith
  nlinarith
