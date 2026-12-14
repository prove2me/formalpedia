-- Prove2me | solution 1 for BoundedPrimeGap.zhang_S1_upper_bound
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-14T07:42:58.66337+00:00
-- url     : https://prove2.me/submissions/932b2cff-18b0-4ff8-8970-70913f89e670
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_58.hex_4b.Def_ZhangSieve
import Definitions.hex_63.hex_eb.Def_ZhangMainTerms
import Theorems.hex_0f.hex_38.Thm_BoundedPrimeGap_zhang_S1_deviation_estimate

open Filter


open BoundedPrimeGap

noncomputable abbrev zhangS1sq {k : ℕ} (h : Fin k → ℕ) (R : ℕ)
    (lam : (Fin k → ℕ) → ℝ) (x : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ioc x (2 * x), (zhangW h R lam n) ^ 2

theorem solution {h : Fin 3500000 → ℕ} (hh : IsAdmissible h) :
    ∃ R : ℕ, ∃ lam : (Fin 3500000 → ℕ) → ℝ,
    ∃ C : ℝ, 0 < C ∧
    ∃ κ1 : ℝ, 0 ≤ κ1 ∧ κ1 < Real.exp (-1200) ∧
    ∃ κ2 : ℝ, 0 ≤ κ2 ∧ κ2 ≤ zhangKappa2Bound κ1 ∧
    ∀ᶠ x : ℕ in atTop,
      Real.log (3 * (x : ℝ)) *
          (∑ n ∈ Finset.Ioc x (2 * x), (zhangW h R lam n) ^ 2)
        ≤ (1168 : ℝ) / 293 * (1 + κ1) * zhangMainTerm x C := by
  rcases zhang_S1_deviation_estimate hh with
    ⟨R, lam, C, hC, κ1, hκ1nonneg, hκ1, κ2, hκ2nonneg, hκ2, hdev⟩
  have hb : zhangKappa2Bound κ1 =
      κ1 * ((3500000 : ℝ) * 3500361 * (293 / 292) / (361 * 362)) := by
    norm_num [zhangKappa2Bound, zhangK, zhangL0]
  refine ⟨R, lam, C, hC, κ1, hκ1nonneg, hκ1, κ2, hκ2nonneg, ?_, ?_⟩
  · rwa [hb]
  · filter_upwards [hdev] with x hx
    have hx' := hx
    rw [abs_le] at hx'
    change Real.log (3 * (x : ℝ)) * zhangS1sq h R lam x ≤ _
    nlinarith [hx'.2]

