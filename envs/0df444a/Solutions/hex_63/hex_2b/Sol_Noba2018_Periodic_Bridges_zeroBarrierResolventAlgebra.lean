-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.zeroBarrierResolventAlgebra
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:10:57.767793+00:00
-- url     : https://prove2.me/submissions/a1266bce-f7e4-46d9-8f9b-24a40284346d

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.Tactic
open Noba2018.Periodic AvramDividend.Classical MeasureTheory
open scoped NNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q r : ℝ) (W V : ℝ → ℝ) (x : ℝ) (hθ : phi L (q+r) ≠ 0)
    (hConv : V x-W x = r*convolution W V 0 x) :
    let θ := phi L (q+r)
    let A := W x+r*convolution W V 0 x-r*W 0*Wbar V x-V x*g L q r W 0/θ
    A = W 0*(r*(V x/θ-Wbar V x)) := by
  dsimp only
  have hg : g L q r W 0 = phi L (q+r)-r*W 0 := by
    simp [g,Ztilt,AvramDividend.Penalty2015.exponentialScale]
  rw [hg, ← hConv]
  field_simp [hθ]
  ring
