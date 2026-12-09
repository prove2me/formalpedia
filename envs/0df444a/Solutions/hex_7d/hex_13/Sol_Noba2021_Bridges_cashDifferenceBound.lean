-- Prove2me | solution 1 for Noba2021.Bridges.cashDifferenceBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:39:10.130945+00:00
-- url     : https://prove2.me/submissions/fff4f1c1-eb99-4ffc-86a1-7a1d95943914

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_36.hex_fc.Thm_Noba2021_Bridges_cashPathAdd
import Theorems.hex_59.hex_82.Thm_Noba2021_Bridges_boundedCumulativeCash
import Mathlib
open MeasureTheory Set Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (A B : ℝ≥0 → ℝ)
    (hB : Monotone B) (hB0 : 0 ≤ B 0)
    (hAr : ∀ t, ContinuousWithinAt A (Ici t) t)
    (hBr : ∀ t, ContinuousWithinAt B (Ici t) t)
    (q e : ℝ) (hq : 0 ≤ q)
    (hm : Monotone (fun t => A t-B t))
    (hbd : ∀ t, A t-B t ∈ Icc 0 e) :
    discountedIntegral q B ≤ discountedIntegral q A ∧
      discountedIntegral q A ≤ discountedIntegral q B + ENNReal.ofReal e := by
  let C (t : ℝ≥0) := A t-B t
  have hc : ∀ t, ContinuousWithinAt C (Ici t) t := fun t => (hAr t).sub (hBr t)
  have heq : A = fun t => B t+C t := funext fun _ => by dsimp [C]; ring
  have hh := Noba2021.Bridges.cashPathAdd B C hB hB0 hBr hm (hbd 0).1 hc q
  rw [← heq] at hh
  rewrite [hh]
  exact ⟨le_self_add,add_le_add le_rfl
    (Noba2021.Bridges.boundedCumulativeCash C hm (hbd 0).1 hc q e hq (fun t => (hbd t).2))⟩
