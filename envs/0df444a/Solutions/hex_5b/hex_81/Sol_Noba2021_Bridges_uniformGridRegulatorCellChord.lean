-- Prove2me | solution 1 for Noba2021.Bridges.uniformGridRegulatorCellChord
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:08:00.82011+00:00
-- url     : https://prove2.me/submissions/a94586aa-0ab4-4008-b7fc-a6d121f3dc2b

import Theorems.hex_e3.hex_47.Thm_Noba2021_Bridges_uniformTimeGridEndpointLimits
import Mathlib
open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (A : ℝ → ℝ) (T s l : ℝ) (hT : 0<T) (hs : s∈Ioc (0:ℝ) T)
    (hR : ContinuousWithinAt A (Ici s) s) (hL : Tendsto A (𝓝[<] s) (𝓝 l)) :
    let δ (n : ℕ) := T/((n:ℝ)+1)
    let k (n : ℕ) := ⌈s/δ n⌉₊ - 1
    Tendsto (fun n => A (((k n:ℝ)+1)*δ n)-A ((k n:ℝ)*δ n)) atTop (𝓝 (A s-l)) := by
  dsimp only
  have H := Noba2021.Bridges.uniformTimeGridEndpointLimits T s hT hs
  exact (hR.tendsto.comp H.2).sub (hL.comp H.1)
