-- Prove2me | solution 1 for Noba2021.Bridges.barrierGapCashContactBounds
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:45:38.027309+00:00
-- url     : https://prove2.me/submissions/2797316d-d943-4389-8cc4-1e0c6b381464

import Mathlib
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem solution (a b : ℝ) (Y Z : ℝ → ℝ) (L R : StieltjesFunction ℝ)
    (hG : ∀ t, Z t-Y t=L t-R t)
    (hY : ∀ t, Y t ∈ Icc 0 a) (hZ : ∀ t, Z t ∈ Icc 0 b)
    (hO : ∀ t, Z t-Y t ∈ Icc 0 (b-a)) :
    (∀ s t, s ≤ t → Z s=0 → Z t=b → ENNReal.ofReal (b-a) ≤ L.measure (Ioc s t)) ∧
    (∀ s t, s ≤ t → Z s=b → Z t=0 → ENNReal.ofReal (b-a) ≤ R.measure (Ioc s t)) ∧
    (∀ s t, s ≤ t → R t=R s → L.measure (Ioc s t) ≤ ENNReal.ofReal (b-a)) ∧
    (∀ s t, s ≤ t → L t=L s → R.measure (Ioc s t) ≤ ENNReal.ofReal (b-a)) := by
  have h0 (x : ℝ) (hx : Z x=0) : Z x-Y x=0 := by
    linarith [(hO x).1,(hY x).1]
  have h1 (x : ℝ) (hx : Z x=b) : Z x-Y x=b-a := by
    linarith [(hO x).2,(hY x).2]
  refine ⟨?_,?_,?_,?_⟩
  · intro s t hst hs ht
    rw [L.measure_Ioc]
    exact ENNReal.ofReal_le_ofReal (by linarith [h0 s hs,h1 t ht,hG s,hG t,R.mono hst])
  · intro s t hst hs ht
    rw [R.measure_Ioc]
    exact ENNReal.ofReal_le_ofReal (by linarith [h1 s hs,h0 t ht,hG s,hG t,L.mono hst])
  · intro s t hst hs
    rw [L.measure_Ioc]
    exact ENNReal.ofReal_le_ofReal (by linarith [(hO s).1,(hO t).2,hG s,hG t])
  · intro s t hst hs
    rw [R.measure_Ioc]
    exact ENNReal.ofReal_le_ofReal (by linarith [(hO s).2,(hO t).1,hG s,hG t])
