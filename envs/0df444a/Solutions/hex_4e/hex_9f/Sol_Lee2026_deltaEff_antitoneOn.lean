-- Prove2me | solution 1 for Lee2026.deltaEff_antitoneOn
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T09:28:35.47247+00:00
-- url     : https://prove2.me/submissions/997bb280-aa8b-43b5-b658-a7e143bd0abc

import Definitions.hex_3c.hex_fa.Def_Lee2026_Defs
import Mathlib
open Lee2026

open RealInnerProductSpace

theorem solution {δ : ℝ} (hδ : 0 ≤ δ) : AntitoneOn (deltaEff δ) (Set.Icc 0 1) := by
  intro a ha b hb hab
  have h2 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha.1 hab 2
  unfold deltaEff
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg hδ (sub_nonneg.2 h2)]


