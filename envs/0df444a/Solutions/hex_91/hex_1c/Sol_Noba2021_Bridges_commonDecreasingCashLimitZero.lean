-- Prove2me | solution 1 for Noba2021.Bridges.commonDecreasingCashLimitZero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:59:28.765062+00:00
-- url     : https://prove2.me/submissions/40982e56-5355-4775-9642-2bf95f45d061

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_5a.hex_01.Thm_Noba2021_Bridges_decreasingCashLimit
import Theorems.hex_dc.hex_9d.Thm_Noba2021_Bridges_pathMeasureDominatedByCumulativeIncrements
import Theorems.hex_e2.hex_f3.Thm_Noba2021_Bridges_cumulativeCashZeroOfNullCover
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
    (S T : ℕ → Set ℝ)
    (hcover : (⋃ k, S k) ∪ (⋃ k, T k) = univ)
    (hSA : ∀ k, ∃ n, pathMeasure (A n) (S k) = 0)
    (hTB : ∀ k, ∃ n, pathMeasure (B n) (T k) = 0) :
    ∀ t, Tendsto (fun n => A n t) atTop (𝓝 0) ∧ Tendsto (fun n => B n t) atTop (𝓝 0) := by
  let L (t : ℝ≥0) := ⨅ n, A n t
  let R (t : ℝ≥0) := ⨅ n, B n t
  obtain ⟨hl,hlm,hlr,hL,hLg⟩ :=
    Noba2021.Bridges.decreasingCashLimit A hnA hmA hrA haA hgA
  obtain ⟨hr,hrm,hrr,hR,hRg⟩ :=
    Noba2021.Bridges.decreasingCashLimit B hnB hmB hrB haB hgB
  have heq : L = R := by
    funext t
    exact sub_eq_zero.mp (tendsto_nhds_unique ((hL t).sub (hR t)) (he t))
  have hLdom (n : ℕ) : pathMeasure L ≤ pathMeasure (A n) :=
    Noba2021.Bridges.pathMeasureDominatedByCumulativeIncrements (A n) L hlm (hl 0) (hrA n) hlr
      (hLg n).1 (hLg n).2.1
  have hRdom (n : ℕ) : pathMeasure R ≤ pathMeasure (B n) :=
    Noba2021.Bridges.pathMeasureDominatedByCumulativeIncrements (B n) R hrm (hr 0) (hrB n) hrr
      (hRg n).1 (hRg n).2.1
  have hSn : pathMeasure L (⋃ k, S k) = 0 := by
    apply measure_iUnion_null
    intro k
    obtain ⟨n,hn⟩ := hSA k
    exact le_antisymm ((hLdom n (S k)).trans hn.le) bot_le
  have hTn : pathMeasure L (⋃ k, T k) = 0 := by
    rw [heq]
    apply measure_iUnion_null
    intro k
    obtain ⟨n,hn⟩ := hTB k
    exact le_antisymm ((hRdom n (T k)).trans hn.le) bot_le
  have hz := Noba2021.Bridges.cumulativeCashZeroOfNullCover L hlm (hl 0) hlr _ _ hcover hSn hTn
  intro t
  have hzR : R t = 0 := heq ▸ hz t
  exact ⟨(hz t) ▸ hL t,hzR ▸ hR t⟩
