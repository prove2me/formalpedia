-- Prove2me | solution 1 for Mata2024.Bridges.clippedPayoffSlopeEndpoints
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:08:32.108729+00:00
-- url     : https://prove2.me/submissions/74e881af-7e6f-4d01-91ea-b8f347503527

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_8a.hex_3f.Thm_Mata2024_Bridges_concaveRightSlopes
import Mathlib
open MeasureTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (α r β : ℝ) (hr : 0 < r) (w : ℝ→ℝ) (hw : Payoff w α r β)
    (hLeft : ∀ x > 0,
      Tendsto (fun y => rightSlope w (max 0 y)) (𝓝[<] x) (𝓝 (leftSlope w x)) ∧
        leftSlope w x ∈ Icc 0 (β*α/r)) :
    let l (p y : ℝ) := β*α-r*mixedSlope w p y
    Measurable (l 0) ∧ Measurable (l 1) ∧
      (∀ y, ‖l 0 y‖ ≤ β*α) ∧ (∀ y, ‖l 1 y‖ ≤ β*α) ∧
      (∀ p y, l p y = (1-p)*l 0 y+p*l 1 y) ∧
      (∀ y > 0, Tendsto (l 0) (𝓝[<] y) (𝓝 (l 1 y))) ∧
      (∀ y ≥ 0, l 0 y = β*α-r*rightSlope w y) := by
  let R (y : ℝ) := rightSlope w (max 0 y)
  let L (y : ℝ) := if y ≤ 0 then rightSlope w 0 else leftSlope w y
  let l (p y : ℝ) := β*α-r*mixedSlope w p y
  obtain ⟨_,hRange,hChord,_⟩ := Mata2024.Bridges.concaveRightSlopes w (β*α/r)
    hw.2.2.1 hw.2.2.2.1
  have hA : Antitone R := by
    intro a b hab
    rcases (max_le_max_left 0 hab).eq_or_lt with he|hl
    · simp [R,he]
    · exact (hChord _ (le_max_left 0 a) _ hl).1.trans (hChord _ (le_max_left 0 a) _ hl).2
  have hAR (y : ℝ) : l 0 y = β*α-r*R y := by
    by_cases h : y ≤ 0
    · simp [l,mixedSlope,R,max_eq_left h,h]
    · simp [l,mixedSlope,R,max_eq_right (le_of_not_ge h),h]
  have hAL (y : ℝ) : l 1 y = β*α-r*L y := by
    by_cases h : y ≤ 0 <;> simp [l,mixedSlope,L,h]
  have hLA : Antitone L := by
    intro a b hab
    by_cases hb : b ≤ 0
    · simp [L,hb,hab.trans hb]
    have hb' : 0<b := lt_of_not_ge hb
    rcases hab.eq_or_lt with he|hl
    · rw [he]
    have hL (x : ℝ) (hx : 0<x) : leftSlope w x = sInf (R '' Iio x) := by
      exact tendsto_nhds_unique (hLeft x hx).1 (hA.tendsto_nhdsLT x)
    have hBr (x : ℝ) : BddBelow (R '' Iio x) := ⟨0, by
      rintro z ⟨y,hy,rfl⟩; exact (hRange _ (le_max_left 0 y)).1⟩
    rw [show L b = leftSlope w b by simp [L,hb],hL b hb']
    by_cases ha : a ≤ 0
    · rw [show L a = R 0 by simp [L,R,ha]]
      exact csInf_le (hBr b) ⟨0,hb',rfl⟩
    · rw [show L a = leftSlope w a by simp [L,ha],hL a (lt_of_not_ge ha)]
      exact csInf_le_csInf (hBr b) ((show (Iio a).Nonempty from ⟨a-1,by change a-1<a; linarith⟩).image R)
        (image_mono (Iio_subset_Iio hab))
  have hBound (k : ℝ) (hk : k ∈ Icc 0 (β*α/r)) : ‖β*α-r*k‖ ≤ β*α := by
    have H := (le_div_iff₀ hr).mp hk.2
    rw [Real.norm_eq_abs,abs_of_nonneg (by linarith)]
    linarith [mul_nonneg hr.le hk.1]
  have hLo (y : ℝ) : L y ∈ Icc 0 (β*α/r) := by
    by_cases hy : y ≤ 0
    · simpa [L,hy] using hRange 0 le_rfl
    · simpa [L,hy] using (hLeft y (lt_of_not_ge hy)).2
  have hM0 : Measurable (l 0) := by
    rw [show l 0 = (fun y => β*α-r*R y) from funext hAR]
    exact measurable_const.sub (hA.measurable.const_mul r)
  have hM1 : Measurable (l 1) := by
    rw [show l 1 = (fun y => β*α-r*L y) from funext hAL]
    exact measurable_const.sub (hLA.measurable.const_mul r)
  change Measurable (l 0) ∧ Measurable (l 1) ∧
    (∀ y, ‖l 0 y‖ ≤ β*α) ∧ (∀ y, ‖l 1 y‖ ≤ β*α) ∧
    (∀ p y, l p y = (1-p)*l 0 y+p*l 1 y) ∧
    (∀ y > 0, Tendsto (l 0) (𝓝[<] y) (𝓝 (l 1 y))) ∧
    (∀ y ≥ 0, l 0 y = β*α-r*rightSlope w y)
  refine ⟨hM0,hM1,fun y => by rw [hAR]; exact hBound (R y) (hRange _ (le_max_left 0 y)),
    fun y => by rw [hAL]; exact hBound (L y) (hLo y),?_,?_,?_⟩
  · intro p y
    rw [hAR,hAL]
    by_cases hy : y ≤ 0
    · simp [l,mixedSlope,R,L,hy,max_eq_left hy]
      ring
    · simp [l,mixedSlope,R,L,hy,max_eq_right (le_of_not_ge hy)]
      ring
  · intro y hy
    change Tendsto (l 0) _ (𝓝 (l 1 y))
    rw [show l 0 = (fun z => β*α-r*R z) from funext hAR,hAL]
    simp only [L,not_le.mpr hy,if_false]
    exact tendsto_const_nhds.sub (tendsto_const_nhds.mul (hLeft y hy).1)
  · intro y hy
    change l 0 y = _
    rw [hAR]
    simp [R,max_eq_right hy]
