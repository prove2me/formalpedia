-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.two_sided_terminal_exits_split
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:41:29.85896+00:00
-- url     : https://prove2.me/submissions/98c7e03a-69f8-4037-a061-d68a8180bbf8

import Definitions.hex_a8.hex_dd.Def_Kyprianou_Ch08_SupImpulseRenewalCore
import Theorems.hex_5c.hex_78.Thm_Kyprianou_Ch08_StageB_source_cycle_clocks_agree_avram
import Theorems.hex_01.hex_44.Thm_AvramDividend_Classical_firstUpcrossing_value_eq_threshold
import Theorems.hex_a9.hex_c8.Thm_AvramDividend_Classical_chat03_official_strict_passage_no_finite_ties
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Set MeasureTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB AvramDividend.Classical
open scoped NNReal ENNReal

private theorem tilt_at_clock_cases (Y : ℝ≥0 → ℝ) (q θ : ℝ) (L : WithTop ℝ≥0) :
    let l : ℝ≥0∞ := L
    (match L with
      | ⊤ => 0
      | (t : ℝ≥0) => Real.exp (-q * (t : ℝ) + θ * Y t)) =
      (if l = ⊤ then 0 else Real.exp (-q * (l.toNNReal : ℝ) + θ * Y l.toNNReal)) := by
  dsimp only
  cases L using WithTop.recTopCoe
  · change (0 : ℝ) = if (⊤ : ℝ≥0∞) = ⊤ then 0 else _
    rw [if_pos rfl]
  · simp [ENNReal.toNNReal_coe]

theorem solution {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} (A : SpectrallyNegativeLevy P F)
    (q θ r b : ℝ) (hr : 0 ≤ r) (hrb : r ≤ b) (hb : 0 < b) (w : Ω) :
    let Y := shifted A.X r
    let U := tauPlus Y b w
    let L := tauMinus Y 0 w
    let T : ℝ≥0∞ := min L U
    (if T = ⊤ then 0 else Real.exp (-q * (T.toNNReal : ℝ) + θ * Y T.toNNReal w)) =
      strictDownTiltedCyclePayoff A.X q θ r b w +
        Real.exp (θ*b) * strictUpperCycleDiscount A.X q r b w := by
  classical
  intro Y U L T
  obtain ⟨hU,hL⟩ := source_cycle_clocks_agree_avram A r b hr hrb w
  change @Eq ℝ≥0∞ U (twoSidedExitUpTime A (b-r) w) at hU
  change @Eq ℝ≥0∞ L (twoSidedExitDownTime A (-r) w) at hL
  let l : ℝ≥0∞ := L
  let u : ℝ≥0∞ := U
  have hDownEq : strictDownTiltedCyclePayoff A.X q θ r b w = if L < U then
      (if l = ⊤ then 0 else Real.exp (-q * (l.toNNReal : ℝ) + θ * Y l.toNNReal w)) else 0 := by
    change (if L < U then (match L with
      | ⊤ => 0 | (t : ℝ≥0) => Real.exp (-q * (t : ℝ) + θ * Y t w)) else 0) = _
    rw [tilt_at_clock_cases]
  have hUpEq : strictUpperCycleDiscount A.X q r b w = if U < L then
      discountedAt q U else 0 := rfl
  rw [hDownEq,hUpEq]
  rcases lt_trichotomy L U with hd | heq | hu
  · have hT : T = l := min_eq_left hd.le
    rw [hT, if_pos hd, if_neg (not_lt_of_ge hd.le), mul_zero, add_zero]
  · have htop : U = ⊤ := by
      by_contra hne
      obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hne
      exact chat03_official_strict_passage_no_finite_ties A w (-r) (b-r) (by linarith) t
        (hU.symm.trans ht.symm) (hL.symm.trans (heq.trans ht.symm))
    have hTopE : u = ⊤ := htop
    have hT : T = (⊤ : ℝ≥0∞) := by
      have hh : T = u := by
        change min l u = u
        have he : l = u := heq
        rw [he,min_self]
      exact hh.trans hTopE
    rw [hT, if_pos rfl, if_neg (not_lt_of_ge heq.ge), if_neg (not_lt_of_ge heq.le), mul_zero, add_zero]
  · have hT : T = u := min_eq_right hu.le
    have hfin : U ≠ ⊤ := (hu.trans_le le_top).ne
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hfin
    have hAt : A.X t w = b-r := firstUpcrossing_value_eq_threshold A (b-r)
      (sub_nonneg.mpr hrb) w t (ht.trans hU)
    have hY : Y t w = b := by unfold Y shifted; linarith
    have hUE : u = (t : ℝ≥0∞) := ht.symm
    have hUD : discountedAt q U = Real.exp (-q * (t : ℝ)) := by rw [← ht]; rfl
    rw [hT, if_neg (not_lt_of_ge hu.le), zero_add, if_pos hu, hUD, hUE]
    simp only [ENNReal.toNNReal_coe, if_neg ENNReal.coe_ne_top, hY, ← Real.exp_add]
    congr 1
    ring
