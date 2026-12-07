-- Prove2me | solution 1 for SignOpNorm.lemma3_rigidity
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T15:22:48.430482+00:00
-- url     : https://prove2.me/submissions/dd592e0a-944c-479f-911c-096fa598059c

import Definitions.hex_5d.hex_b7.Def_SignOpNorm_Basic
open SignOpNorm

open SignOpNorm in
theorem solution (g : ℝ → ℝ) (hg : ContinuousOn g (Set.Icc 0 1))
    (hnn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g x) (hint : ∫ x in (0 : ℝ)..1, g x = 0) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = 0 := by
  intro x hx
  by_contra hne
  have hlt : 0 < g x := lt_of_le_of_ne (hnn x hx) (Ne.symm hne)
  have := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num : (0:ℝ) < 1) continuousOn_const hg
    (fun y hy => hnn y (Set.Ioc_subset_Icc_self hy)) ⟨x, hx, hlt⟩
  simp at this
  linarith
