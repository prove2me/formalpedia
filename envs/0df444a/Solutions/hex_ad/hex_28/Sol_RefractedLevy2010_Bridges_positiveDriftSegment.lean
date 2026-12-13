-- Prove2me | solution 1 for RefractedLevy2010.Bridges.positiveDriftSegment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T10:51:07.879587+00:00
-- url     : https://prove2.me/submissions/3acd85af-5399-40f6-827d-f9cc9e3694b0

import Mathlib

open MeasureTheory Set

theorem solution (d δ b x : ℝ) (hδ : 0 < δ) (hd : δ < d) :
    let L := max 0 ((b-x)/d)
    let v : ℝ → ℝ := fun t => x+d*t-δ*max 0 (t-L)
    (∀ t ≥ 0, v t = x+d*t - δ *
      ∫ s in (0 : ℝ)..t, if b < v s then (1 : ℝ) else 0) ∧
    (∀ t > 0, b < v t ↔ L < t) ∧
    Continuous v := by
  let L := max 0 ((b-x)/d)
  let v : ℝ → ℝ := fun t => x+d*t-δ*max 0 (t-L)
  have hd0 := hδ.trans hd
  have hL : 0 ≤ L := le_max_left _ _
  have hbL : b ≤ x+d*L := by
    have h := (div_le_iff₀ hd0).mp (le_max_right 0 ((b-x)/d))
    linarith
  have hA (t : ℝ) (ht : 0 < t) : b < v t ↔ L < t := by
    by_cases h : L < t
    · simp only [h, iff_true]
      rw [show v t = x+d*t-δ*(t-L) by simp [v,max_eq_right (sub_nonneg.mpr h.le)]]
      linarith [mul_pos (sub_pos.mpr hd) (sub_pos.mpr h)]
    · simp only [h,iff_false,not_lt]
      have htL : t ≤ L := le_of_not_gt h
      have hLpos := ht.trans_le htL
      have hfrac : 0 < (b-x)/d := by simpa [L, lt_max_iff] using hLpos
      have hLeq : L = (b-x)/d := max_eq_right hfrac.le
      have hEq : x+d*L = b := by rw [hLeq]; field_simp [hd0.ne']; ring
      have hv : v t = x+d*t := by simp [v,max_eq_left (sub_nonpos.mpr htL)]
      rw [hv,← hEq]
      gcongr
  refine ⟨?_, hA, ?_⟩
  · intro t ht
    have hJ : (∫ s in (0 : ℝ)..t, if b < v s then (1 : ℝ) else 0) = max 0 (t-L) := by
      rw [intervalIntegral.integral_of_le ht]
      have hE : EqOn (fun s : ℝ => if b < v s then (1 : ℝ) else 0)
          ((Ioi L).indicator (fun _ => (1 : ℝ))) (Ioc 0 t) := by
        intro s hs
        simp only [hA s hs.1,indicator,mem_Ioi]
      rw [setIntegral_congr_fun measurableSet_Ioc hE,integral_indicator measurableSet_Ioi,
        Measure.restrict_restrict measurableSet_Ioi]
      by_cases hLt : L ≤ t
      · have hSet : Ioi L ∩ Ioc 0 t = Ioc L t := by
          ext s
          simp only [mem_inter_iff,mem_Ioi,mem_Ioc]
          constructor <;> intro hs
          · exact ⟨hs.1,hs.2.2⟩
          · exact ⟨hs.1,hL.trans_lt hs.1,hs.2⟩
        rw [hSet]
        simp [hLt, max_eq_right (sub_nonneg.mpr hLt)]
      · have hSet : Ioi L ∩ Ioc 0 t = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro s hs
          exact hLt ((mem_Ioi.mp hs.1).le.trans hs.2.2)
        rw [hSet]
        simp [max_eq_left (sub_nonpos.mpr (le_of_not_ge hLt))]
    rw [hJ]
  · change Continuous v
    unfold v
    fun_prop
