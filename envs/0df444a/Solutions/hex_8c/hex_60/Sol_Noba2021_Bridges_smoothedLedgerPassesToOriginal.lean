-- Prove2me | solution 1 for Noba2021.Bridges.smoothedLedgerPassesToOriginal
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-09T22:24:47.499031+00:00
-- url     : https://prove2.me/submissions/1507c560-adc5-44c3-8efd-898a2a9ca26c

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution (A Z L R β J : ℝ)
    (Aε Zε Jε Cε : ℝ → ℝ)
    (hA : Tendsto Aε (𝓝[>] (0:ℝ)) (𝓝 A))
    (hZ : Tendsto Zε (𝓝[>] (0:ℝ)) (𝓝 Z))
    (hJ : Tendsto Jε (𝓝[>] (0:ℝ)) (𝓝 J))
    (hC : Tendsto Cε (𝓝[>] (0:ℝ)) (𝓝 0))
    (h : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ),
      Zε ε-Aε ε+L-β*R=Jε ε+Cε ε) :
    Z-A+L-β*R=J := by
  have hLHS : Tendsto (fun ε => Zε ε - Aε ε + L - β * R)
      (𝓝[>] (0 : ℝ)) (𝓝 (Z - A + L - β * R)) := by
    simpa using ((hZ.sub hA).add_const L).sub_const (β * R)
  have hRHS : Tendsto (fun ε => Jε ε + Cε ε)
      (𝓝[>] (0 : ℝ)) (𝓝 J) := by
    simpa using hJ.add hC
  have hRHS' : Tendsto (fun ε => Jε ε + Cε ε)
      (𝓝[>] (0 : ℝ)) (𝓝 (Z - A + L - β * R)) :=
    hLHS.congr' h
  exact tendsto_nhds_unique hRHS' hRHS
