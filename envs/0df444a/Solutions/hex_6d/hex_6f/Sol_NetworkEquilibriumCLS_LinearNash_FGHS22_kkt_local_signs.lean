-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.FGHS22.kkt_local_signs
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:46:22.609748+00:00
-- url     : https://prove2.me/submissions/dbc31459-8ef0-4da5-8b31-ed6fd89bd79f

import Mathlib
import Definitions.hex_1c.hex_1a.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Grid
import Definitions.hex_72.hex_19.Def_NetworkEquilibriumCLS_LinearNash_KKT2DPromise

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.FGHS22

theorem solution (D : ℤ → ℤ → Corner) (N : ℕ) (z : Fin 2 → ℝ) (ε : ℝ)
    (hε : ε ≤ 1 / 100)
    (hk : BoxSigns (fun i : Fin 2 => if i = 0 then gridFx D N (N * z 0) (N * z 1)
      else gridFy D N (N * z 0) (N * z 1)) z ε) :
    let s := gridSq D (cellIdx N (N * z 0)) (cellIdx N (N * z 1))
    let a := N * z 0 - cellIdx N (N * z 0)
    let b := N * z 1 - cellIdx N (N * z 1)
    (0 < z 0 → s.fx a b ≤ 1 / 100) ∧ (z 0 < 1 → -(1 / 100) ≤ s.fx a b) ∧
    (0 < z 1 → s.fy a b ≤ 1 / 100) ∧ (z 1 < 1 → -(1 / 100) ≤ s.fy a b) := by
  intro s a b
  obtain ⟨-, hs⟩ := hk
  obtain ⟨p0, q0⟩ := hs 0
  obtain ⟨p1, q1⟩ := hs 1
  simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 from by decide] at p0 q0 p1 q1
  unfold gridFx at p0 q0
  unfold gridFy at p1 q1
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := p0 h; linarith
  · have := q0 h; linarith
  · have := p1 h; linarith
  · have := q1 h; linarith
