-- Prove2me | solution 1 for Noba2021.Bridges.cashGapConvergenceFromContacts
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:05:35.724398+00:00
-- url     : https://prove2.me/submissions/166d6392-8b7b-412b-9357-1b8dcacafc1b

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_91.hex_1c.Thm_Noba2021_Bridges_commonDecreasingCashLimitZero
import Theorems.hex_bd.hex_0f.Thm_Noba2021_Bridges_separatedRegulatorContactCovers
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (A B : ℕ → ℝ≥0 → ℝ)
    (hnA : ∀ n t, 0 ≤ A n t) (hnB : ∀ n t, 0 ≤ B n t)
    (hmA : ∀ n, Monotone (A n)) (hmB : ∀ n, Monotone (B n))
    (hrA : ∀ n t, ContinuousWithinAt (A n) (Ici t) t)
    (hrB : ∀ n t, ContinuousWithinAt (B n) (Ici t) t)
    (haA : ∀ t, Antitone (fun n => A n t))
    (haB : ∀ t, Antitone (fun n => B n t))
    (hgA : ∀ n m, n ≤ m → Monotone (fun t => A n t-A m t))
    (hgB : ∀ n m, n ≤ m → Monotone (fun t => B n t-B m t))
    (he : ∀ t, Tendsto (fun n => A n t-B n t) atTop (𝓝 0))
    (n : ℕ) (a b : ℝ) (ha : 0 < a) (hab : |b-a| < a/6)
    (u v : ℝ → ℝ) (huv : ∀ t ≥ 0, |u t-v t| < a/6)
    (μ ν : Measure ℝ) (hAμ : pathMeasure (A n) ≤ μ) (hBν : pathMeasure (B n) ≤ ν)
    (hμ : μ {t : ℝ | 0 ≤ t ∧ v t = b}ᶜ = 0)
    (hν : ν {t : ℝ | 0 ≤ t ∧ v t = 0}ᶜ = 0) :
    ∀ t, Tendsto (fun n => A n t) atTop (𝓝 0) ∧ Tendsto (fun n => B n t) atTop (𝓝 0) := by
  let S : Set ℝ := {t | t < 0 ∨ u t < 2*a/3}
  let T : Set ℝ := {t | t < 0 ∨ a/3 < u t}
  obtain ⟨hST,hS,hT⟩ :=
    Noba2021.Bridges.separatedRegulatorContactCovers a b ha hab u v huv μ ν hμ hν
  have hSn : pathMeasure (A n) S = 0 := le_antisymm ((hAμ S).trans hS.le) bot_le
  have hTn : pathMeasure (B n) T = 0 := le_antisymm ((hBν T).trans hT.le) bot_le
  refine Noba2021.Bridges.commonDecreasingCashLimitZero A B hnA hnB hmA hmB hrA hrB haA haB
    hgA hgB he (fun _ => S) (fun _ => T) ?_ (fun _ => ⟨n,hSn⟩) (fun _ => ⟨n,hTn⟩)
  simpa only [iUnion_const] using hST
