-- Prove2me | solution 1 for PlatformEntry.Regimes.prop2_second_factor_pos
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:13:48.138465+00:00
-- url     : https://prove2.me/submissions/4b918e29-0a49-4876-80ea-8863f389efaa

import Mathlib
import Definitions.hex_1c.hex_ab.Def_PlatformEntry_Regimes_Model

open PlatformEntry.Regimes

theorem solution (δ f β : ℝ) (hbox : InBox δ f β) (h5 : cond5 δ f β) :
    0 < S2 δ f β := by
  obtain ⟨hd, hd1, hf, hf1, hb, hb1⟩ := hbox
  change 0 < N5 δ f β at h5
  let A := 4 - β ^ 2 * (1 + f)
  let u := 2 * δ - β
  have ht : 0 ≤ 2 - β := by linarith
  have hq : 0 ≤ 1 - f := by linarith
  have hgap : 0 ≤ A - 2 * (2 - β) := by
    have h : 0 ≤ 2 - β * (1 + f) := by linarith [mul_nonneg hb hq]
    dsimp [A]
    linarith only [mul_nonneg hb h]
  have hA : 0 ≤ A := by linarith
  have hm : 0 ≤ A - 2 * u := by dsimp [u]; linarith
  have hp : 0 ≤ A + 2 * u := by dsimp [u]; linarith
  suffices 0 < 2 * S2 δ f β by linarith only [this]
  rcases le_total 0 u with hu | hu
  · rw [show 2 * S2 δ f β = 4 * N5 δ f β + (A - 2 * u) * (A + 2 * u)
        + 2 * A * β * u + (1 - f) * A * u ^ 2 by
          unfold S2 N5 A u
          ring]
    positivity
  · have hn : 0 ≤ -u := neg_nonneg.mpr hu
    have hab : 0 ≤ A + β * u := by linarith only [hp, mul_nonneg ht hn]
    rw [show 2 * S2 δ f β = 8 * N5 δ f β + (A - 2 * (2 - β)) * (A + β * u)
        + (-u) * (2 - β) * (A + 2 * u) + (1 - f) * A * u ^ 2 by
          unfold S2 N5 A u
          ring]
    positivity
