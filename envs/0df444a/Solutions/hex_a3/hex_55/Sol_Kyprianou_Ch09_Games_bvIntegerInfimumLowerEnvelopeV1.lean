-- Prove2me | solution 1 for Kyprianou.Ch09.Games.bvIntegerInfimumLowerEnvelopeV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T19:07:02.240185+00:00
-- url     : https://prove2.me/submissions/678cec1d-c7f2-415d-ba37-823d43ce3ed1

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Order.Filter.IsBounded

open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

/-- For a positive linear drift minus an increasing jump path, a finite
integer-time lower bound loses at most one unit of the linear drift when
extended to all physical times. The selected bound is measurable. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X S : ℝ≥0 → Ω → ℝ) (d : ℝ) (hd : 0 ≤ d)
    (hMeas : ∀ n : ℕ, AEMeasurable (X n) P)
    (hX : ∀ᵐ w ∂P, ∀ t : ℝ≥0, X t w = d * (t : ℝ) - S t w)
    (hMono : ∀ᵐ w ∂P, Monotone (fun t : ℝ≥0 => S t w))
    (hLim : ∀ᵐ w ∂P, Tendsto (fun n : ℕ => X n w) atTop atTop) :
    ∃ Y : Ω → ℝ, AEMeasurable Y P ∧ ∀ᵐ w ∂P, ∀ t : ℝ≥0, Y w ≤ X t w := by
  let R := fun w : Ω => ⨆ n : ℕ, ENNReal.ofReal (-X n w)
  have hmR : AEMeasurable R P :=
    AEMeasurable.iSup (fun n => ENNReal.measurable_ofReal.comp_aemeasurable (hMeas n).neg)
  refine ⟨fun w => -(R w).toReal - d,
    (ENNReal.measurable_toReal.comp_aemeasurable hmR).neg.sub aemeasurable_const, ?_⟩
  filter_upwards [hX, hMono, hLim] with w hXw hMw hLw
  obtain ⟨b, hb⟩ := bddBelow_range_of_tendsto_atTop_atTop hLw
  have hbX (n : ℕ) : b ≤ X n w := hb ⟨n,rfl⟩
  have hRtop : R w ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iSup_le fun n => ENNReal.ofReal_le_ofReal (neg_le_neg (hbX n)))
  have hRX (n : ℕ) : -(R w).toReal ≤ X n w := by
    have hb' := ENNReal.toReal_mono hRtop (le_iSup (fun n : ℕ => ENNReal.ofReal (-X n w)) n)
    by_cases hn : 0 ≤ -X n w
    · rw [ENNReal.toReal_ofReal hn] at hb'
      linarith
    · linarith [ENNReal.toReal_nonneg (a := R w)]
  intro t
  let n := Nat.ceil (t:ℝ)
  have ht : t ≤ (n : ℝ≥0) := by
    apply NNReal.coe_le_coe.mp
    simpa [n] using Nat.le_ceil (t:ℝ)
  have htn : (n : ℝ) ≤ (t:ℝ) + 1 := (Nat.ceil_lt_add_one t.property).le
  have hS := hMw ht
  have hall : X n w - d ≤ X t w := by
    rw [hXw (n : ℝ≥0), hXw t]
    have hd' := mul_le_mul_of_nonneg_left htn hd
    push_cast at hd' ⊢
    linarith [hS]
  exact (sub_le_sub_right (hRX n) d).trans hall
