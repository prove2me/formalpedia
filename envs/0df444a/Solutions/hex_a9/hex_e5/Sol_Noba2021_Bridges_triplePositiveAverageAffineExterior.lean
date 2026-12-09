-- Prove2me | solution 1 for Noba2021.Bridges.triplePositiveAverageAffineExterior
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:08:57.280546+00:00
-- url     : https://prove2.me/submissions/65ffb47a-1b93-4d1b-b99d-5feda3a5438c

import Theorems.hex_f4.hex_fd.Thm_Noba2021_Bridges_positiveIntervalAverageDerivative
import Mathlib
open MeasureTheory Set Filter
set_option autoImplicit false

theorem solution (w : ℝ → ℝ) (hw : Continuous w) (a ε : ℝ) (hε : 0<ε)
    (hAff : ∀ x y, a ≤ x → a ≤ y → w y-w x=y-x) :
    let A (f : ℝ → ℝ) (x : ℝ) := (∫ s in ε..2*ε,f (x+s))/ε
    let G := A (A (A w))
    ∀ x y, a-3*ε ≤ x → a-3*ε ≤ y → G y-G x=y-x := by
  dsimp only
  let A (f : ℝ → ℝ) (x : ℝ) := (∫ s in ε..2*ε,f (x+s))/ε
  have HC (f : ℝ → ℝ) (hf : Continuous f) : Continuous (A f) :=
    (Noba2021.Bridges.positiveIntervalAverageDerivative f ε hf).2.continuous
  have hStep (f : ℝ → ℝ) (hf : Continuous f) (b : ℝ)
      (h : ∀ x y, b ≤ x → b ≤ y → f y-f x=y-x) :
      ∀ x y, b-ε ≤ x → b-ε ≤ y → A f y-A f x=y-x := by
    intro x y hx hy
    have e (s : ℝ) (hs : s∈uIcc ε (2*ε)) : f (y+s)-f (x+s)=y-x := by
      rw [uIcc_of_le (by linarith : ε≤2*ε)] at hs
      rw [h _ _ (by linarith [hs.1]) (by linarith [hs.1])]
      ring
    have hX : IntervalIntegrable (fun s => f (x+s)) volume ε (2*ε) :=
      (hf.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
    have hY : IntervalIntegrable (fun s => f (y+s)) volume ε (2*ε) :=
      (hf.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
    change (∫ s in ε..2*ε,f (y+s))/ε-(∫ s in ε..2*ε,f (x+s))/ε=y-x
    rw [← sub_div,← intervalIntegral.integral_sub hY hX,
      intervalIntegral.integral_congr e,intervalIntegral.integral_const,smul_eq_mul,show 2*ε-ε=ε by ring]
    field_simp [hε.ne']
  have h1 := hStep w hw a hAff
  have h2 := hStep (A w) (HC _ hw) (a-ε) h1
  have h3 := hStep (A (A w)) (HC _ (HC _ hw)) (a-ε-ε) h2
  exact fun x y hx hy => h3 x y (by linarith) (by linarith)
